import AnchorOnline

/-!
Comparison in the offline direction. The auxiliary path follows the two
heavy servers. It stays at the centre until an A-request needs the light,
then stays on the leaf until reset. Both legs are paid for when the
leaf is first needed, with the second leg reserved by adding the bit's
distance from the centre to the running cost. A separate bound when the
bit is still at the centre pays for each such activation.
-/
noncomputable section
namespace PairBridge.Anchor
open ServerCover Online
open scoped Classical
variable {X : Type}

def compareState (x : PairBridge.State X) (b : Online.Star.Point) : Aux X := ((x .H2,x .H3),b)

namespace Env
variable (E : Env X)

def credit (c : Context X) (l : X) : ℝ :=
  if c.fee = 0 then E.d c.home l else c.fee - E.d c.last l

def cap (c : Context X) (p : ℝ) : ℝ := 2*p + 2*c.span + 2*(E.B - c.reserve)

def Compare (c : Context X) (x : PairBridge.State X) (p : ℝ) : Prop :=
  E.dist E.O x ≤ p ∧ c.direct + E.d c.home (x .L) ≤ p ∧
  ∃ (q : Online.Star.Point) (t : ℝ),
    Phase.Path E.auxD E.start (c.stream.map hit) (compareState x q) t ∧
    (q = none ∨ q = mark c.gap c.fee) ∧ t + Online.Star.metric q none ≤ E.cap c p ∧
    (q = none → t + 2*E.credit c (x .L) ≤ E.cap c p)

variable {c : Context X} {x : PairBridge.State X} {p : ℝ}

theorem credit_move (c : Context X) (l l' : X) :
    E.credit c l' ≤ E.credit c l + E.d l l' := by
  unfold credit
  split
  · exact E.metric.tri _ _ _
  · linarith only [E.metric.tri c.last l' l, E.metric.sym l l']

theorem compareMove (h : E.Compare c x p) (y : PairBridge.State X) :
    E.Compare c y (p + E.dist x y) := by
  obtain ⟨far,home,q,t,path,b,low,hold⟩ := h
  have slot2 := E.x_laws.nn (x .H2) (y .H2)
  have slot3 := E.y_laws.nn (x .H3) (y .H3)
  have light := E.nn (x .L) (y .L)
  have paid : E.dist x y = E.d (x .L) (y .L) + E.dx (x .H2) (y .H2) + E.dy (x .H3) (y .H3) := by
    simp only [dist,three,one_mul,d,dx,dy]
  refine ⟨(E.dist_laws.tri _ x _).trans (add_le_add_right far _), ?_, ?_⟩
  · linarith only [E.metric.tri c.home (x .L) (y .L),paid,home,slot2,slot3]
  let extra := E.auxD (compareState x q) (compareState y q)
  have pay : extra = E.dx (x .H2) (y .H2) + E.dy (x .H3) (y .H3) := by
    change (_ + _) + Online.Star.metric q q = _
    rw [Online.Star.metric_laws.zero,add_zero];rfl
  have mv : Phase.Path E.auxD (compareState x q) [] (compareState y q) (extra+0) :=
    .move (.idle _)
  have app := path.join mv
  rw [List.append_nil,add_zero] at app
  refine ⟨q,t+extra,app,b,?_,?_⟩
  · unfold cap at low ⊢
    linarith only [low,pay,paid,slot2,slot3,light]
  · intro z
    have pre := hold z
    unfold cap at pre ⊢
    linarith only [pre,pay,paid,slot2,slot3,E.credit_move c (x .L) (y .L)]

theorem appendBit {s : Raw X} {b : Online.Star.Point} {t : ℝ} {qs : List (Raw X)}
    (path : Phase.Path E.auxD E.start (qs.map hit) (compareState x b) t)
    (q : Online.Star.Point) (served : hit s (compareState x q)) :
    Phase.Path E.auxD E.start ((qs ++ [s]).map hit) (compareState x q) (t + Online.Star.metric b q) := by
  have mv : Phase.Path E.auxD (compareState x b) [hit s] (compareState x q)
      (E.auxD (compareState x b) (compareState x q) + 0) := .move (.hit served (.idle _))
  have bill : E.auxD (compareState x b) (compareState x q) = Online.Star.metric b q := by
    change (E.dx (x .H2) (x .H2) + E.dy (x .H3) (x .H3)) + Online.Star.metric b q = _
    rw [E.x_laws.zero,E.y_laws.zero,zero_add,zero_add]
  rw [bill,add_zero] at mv
  rw [List.map_append,List.map_cons,List.map_nil]
  exact path.join mv

theorem spent_nonneg (g : E.Good c) : 0 ≤ c.reserve - E.rest c := by
  unfold rest
  split <;> linarith only [E.extra_nn g]

theorem cap_mono (g : E.Good c) (r : X) (p : ℝ) :
    E.cap c p ≤ E.cap (E.serveA c r) p := by
  simp only [cap,serveA]
  linarith only [E.spent_nonneg g,E.delta_nn c r]

theorem creditA (c : Context X) (r z : X) :
    E.price c r - E.d r z ≤ E.credit c z + E.delta c r + (c.reserve - E.rest c) := by
  unfold price credit delta rest
  split
  · linarith only [E.metric.tri c.home z r,E.metric.sym z r]
  · linarith only [E.metric.tri c.last r z]

theorem bySlot {r : X} (c : Context X) (a : E.A r) (hx : hit3S E.elig r x) (h : x .L ≠ r) :
    hit (E.query c r) (compareState x none) := by
  obtain ⟨a,ha,he⟩ := hx
  cases a with
  | L => exact False.elim (h ha)
  | H2 =>
    left;left
    rw [E.query_left]; simp [compareState,he,ha]
  | H3 =>
    left;right
    rw [E.query_right _ a]; simp [compareState,he,ha]

theorem compareA (g : E.Good c) (h : E.Compare c x p) {r : X} (a : E.A r) (hx : hit3S E.elig r x) :
    E.Compare (E.serveA c r) x p := by
  obtain ⟨far,home,q,t,path,b,low,hold⟩ := h
  have pos := E.newPositive g a
  have mono := E.cap_mono g r p
  have leaf (q : Online.Star.Point) (eq : q = mark c.gap (E.price c r)) : hit (E.query c r) (compareState x q) :=
    .inr eq.symm
  refine ⟨far,home,?_⟩
  by_cases off : q = none
  · subst q
    have prev := hold rfl
    have bill : t + 2*(E.price c r - E.d r (x .L)) ≤ E.cap (E.serveA c r) p := by
      simp only [cap,serveA] at prev ⊢
      linarith only [prev,E.creditA c r (x .L)]
    by_cases need : ¬ hit (E.query c r) (compareState x none)
    · have l : x .L = r := by_contra fun n => need (E.bySlot c a hx n)
      have h' := E.appendBit path _ (leaf _ rfl)
      refine ⟨mark c.gap (E.price c r),_,h',.inr rfl,?_,fun eq => False.elim (mark_ne _ pos eq)⟩
      rw [l,E.metric.zero] at bill
      rw [Online.Star.metric_laws.sym _ none, radius_mark _ pos.le]
      linarith only [bill]
    · have h' := E.appendBit path none (not_not.mp need)
      rw [Online.Star.metric_laws.zero, add_zero] at h'
      refine ⟨none,t,h',.inl rfl, low.trans mono,?_⟩
      intro _
      change t + 2 * (if E.price c r = 0 then _ else E.price c r - E.d r (x .L)) ≤ _
      rw [if_neg pos.ne']
      exact bill
  · have eq : q = mark c.gap (E.price c r) := by
      have hq := b.resolve_left off
      rw [price,if_neg (fun z => off (by rw [hq,z,mark_zero])),← hq]
    have h' := E.appendBit path q (leaf _ eq)
    rw [Online.Star.metric_laws.zero,add_zero] at h'
    exact ⟨q,t,h',.inr eq,low.trans mono,fun e => False.elim (off e)⟩

theorem anchor_forced {r : X} (h : E.dist E.O x ≤ p) (small : p ≤ E.B)
    (hx : hit3S E.elig r x) (a : ¬ E.A r) : x .L = r := by
  obtain ⟨i,eq,ok⟩ := hx
  have paid := h.trans small
  simp only [dist,three,one_mul] at paid
  have light := E.nn (E.O .L) (x .L)
  have left := E.x_laws.nn (E.O .H2) (x .H2)
  have right := E.y_laws.nn (E.O .H3) (x .H3)
  simp only [dx,dy,d] at light left right
  cases i with
  | L => exact eq
  | H2 =>
    exfalso; apply a; left
    refine ⟨?_,ok⟩
    rw [← eq]
    linarith only [paid,light,right]
  | H3 =>
    exfalso; apply a; right
    refine ⟨?_,ok⟩
    rw [← eq]
    linarith only [paid,light,left]

theorem compareB (g : E.Good c) (h : E.Compare c x p) {r : X} (l : x .L = r) :
    E.Compare (E.anchor c r) x p := by
  obtain ⟨far,home,q,t,path,_,low,_⟩ := h
  have path' := E.appendBit (s:=reset (c.gap + 1)) path none (.inr rfl)
  have bound : t + Online.Star.metric q none ≤ E.cap (E.anchor c r) p := by
    simp only [cap,anchor] at low ⊢
    linarith only [low,E.clear_le g]
  refine ⟨far,?_,none,t+Online.Star.metric q none,path',.inl rfl,?_,?_⟩
  · change c.direct + E.d c.home r + E.d r (x .L) ≤ p
    rw [← l,E.metric.zero,add_zero]
    exact home
  · rw [Online.Star.metric_laws.zero,add_zero]
    exact bound
  · intro _
    simp only [credit,anchor,if_true,l,E.metric.zero,mul_zero,add_zero]
    exact bound

theorem compare_path {z : PairBridge.State X} {qs : List (PairBridge.State X → Prop)} {t : ℝ}
    (path : Phase.Path E.dist x qs z t) :
    ∀ (rs : List X) (pre : List X), qs = rs.map (hit3S E.elig) →
      ∀ p, E.Compare (E.run pre) x p → p + t ≤ E.B →
        E.Compare (E.run (pre ++ rs)) z (p+t) := by
  induction path with
  | idle x =>
    intro rs pre eq p h _
    cases rs with
    | nil => simpa using h
    | cons => simp at eq
  | @move x y z qs t path ih =>
    intro rs pre eq p h small
    rw [← add_assoc] at small ⊢
    exact ih rs pre eq _ (E.compareMove h y) small
  | @hit x z qs q t ok path ih =>
    intro rs pre eq p h small
    cases rs with
    | nil => simp at eq
    | cons r rs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      have budget : p ≤ E.B := (le_add_of_nonneg_right
        ((E.dist_laws.nn _ _).trans (path.direct E.dist_laws))).trans small
      have now : E.Compare (E.run (pre ++ [r])) x p := by
        rw [E.run_snoc]
        by_cases a : E.A r
        · rw [E.stepA _ a]
          exact E.compareA (E.good pre) h a ok
        · rw [E.stepB _ a]
          exact E.compareB (E.good pre) h (E.anchor_forced h.1 budget ok a)
      simpa only [List.append_assoc,List.singleton_append] using ih rs (pre ++ [r]) tail p now small

theorem comparator {rs : List X} (h : Phase.Opt E.dist E.O (rs.map (hit3S E.elig)) p)
    (small : p ≤ E.B) :
    (E.run rs).direct ≤ p ∧ ∀ q,
      Phase.Opt E.auxD E.start ((E.run rs).stream.map hit) q → q ≤ 4*E.B + 2*(E.run rs).span := by
  have initOK : E.Compare E.init E.O 0 := by
    refine ⟨le_of_eq (E.dist_laws.zero _),?_,none,0,.idle _,.inl rfl,?_,?_⟩ <;>
      simp [init,cap,credit,E.metric.zero,Online.Star.metric_laws.zero]
  obtain ⟨z,hz⟩ := h.1
  have cmp := E.compare_path hz rs [] rfl 0 initOK (by simpa)
  rw [zero_add,List.nil_append] at cmp
  obtain ⟨_,home,q,t,hp,_,low,_⟩ := cmp
  refine ⟨(le_add_of_nonneg_right (E.nn _ _)).trans home,?_⟩
  intro v hv
  have vt := hv.2 _ _ hp
  unfold cap at low
  linarith only [vt,low,Online.Star.metric_laws.nn q none,(E.good rs).2.2.2.1,small]

end Env
end PairBridge.Anchor
