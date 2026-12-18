import Mathlib.Topology.MetricSpace.Defs
import AnchorDefs
import Star
import BasicServer
/-!
The online translation to the paper's intrinsically priced star. A gap
number is the number of anchors already read. Resets reveal no price.
Every query carries exactly the current (gap, positive price) leaf. On a metric, we add B
to the initial gap's leaf price only. On a pseudometric the same budget B
is shared over the nonempty gaps by successive halving. This gives
positive prices even if a distinct anchor and A-request are zero apart.
-/
noncomputable section
namespace PairBridge.Anchor
open ServerCover Online
open scoped Classical
variable {X : Type}

structure Env (X : Type) where
  D : Transfer.Dist X ℝ
  v : ℝ
  u : ℝ
  elig : X → Label → Prop
  O : PairBridge.State X
  B : ℝ
  hv : 1 ≤ v
  hu : v ≤ u
  light : ∀ r, elig r .L
  positive : 0 < B

abbrev Raw (X : Type) := Online.Star.Input X
abbrev Aux (X : Type) := Online.Star.Lifted X
def rx (r : Raw X) := Online.Star.left r.1
def ry (r : Raw X) := Online.Star.right r.1
def rb (r : Raw X) := r.2
abbrev legal (xs : List (Raw X)) := By.Legal rx ry rb none xs
abbrev hit (r : Raw X) (s : Aux X) := By.hit rx ry rb r s
/-- The separate real-line comparison in StarLift uses this metric. -/
def db (a b : ℝ) := |a-b|
theorem bit_metric : Phase.DistLaws db where
  nn _ _ := abs_nonneg _
  zero x := by simp [db]
  sym := abs_sub_comm
  tri := abs_sub_le

def mark (g : ℕ) (b : ℝ) : Online.Star.Point :=
  if h : 0 < b then some (g,⟨b,h⟩) else none
@[simp] theorem mark_zero (g : ℕ) : mark g 0 = none := by simp [mark]
theorem mark_ne {b : ℝ} (g : ℕ) (p : 0 < b) : mark g b ≠ none := by simp [mark,p]
theorem radius_mark {b : ℝ} (g : ℕ) (p : 0 ≤ b) : Online.Star.metric none (mark g b) = b := by
  rcases p.eq_or_lt with h|h
  · rw [←h,mark_zero,Online.Star.metric_laws.zero]
  · simp [mark,h,Online.Star.metric,Online.Star.size]

structure Context (X : Type) where
  stream : List (Raw X)
  home : X
  last : X
  fee : ℝ
  reserve : ℝ
  span : ℝ
  direct : ℝ
  gap : ℕ

namespace Env
variable (E : Env X)

def A := active E.D E.v E.u E.elig E.O E.B
abbrev d := E.D.d
abbrev dist := three E.D 1 E.v E.u
abbrev dx := fun x y => E.v * E.d x y
abbrev dy := fun x y => E.u * E.d x y
abbrev auxD := By.dist E.dx E.dy Online.Star.metric
abbrev start : Aux X := ((E.O .H2, E.O .H3), none)
theorem nn (x y : X) : 0 ≤ E.d x y := RealSplice.distance_nonnegative _ _ _
theorem vp : 0 ≤ E.v := le_trans zero_le_one E.hv
theorem up : 0 ≤ E.u := le_trans E.vp E.hu
theorem metric : Phase.DistLaws E.d := ⟨E.nn,E.D.zero,E.D.sym,E.D.tri⟩
theorem dist_laws : Phase.DistLaws E.dist := three_laws E.D 1 E.v E.u zero_le_one E.vp E.up
theorem x_laws : Phase.DistLaws E.dx := scaled_laws E.metric E.vp
theorem y_laws : Phase.DistLaws E.dy := scaled_laws E.metric E.up
theorem aux_laws : Phase.DistLaws E.auxD := By.metric E.x_laws E.y_laws Online.Star.metric_laws

def init : Context X := ⟨[],E.O .L,E.O .L,0,E.B,0,0,0⟩
def proper := ∀ x y, E.d x y = 0 → x = y
def extra (c : Context X) := if E.proper then c.reserve else c.reserve / 2
def clear (c : Context X) := if E.proper then 0 else c.reserve
def price (c : Context X) (r : X) :=
  if c.fee = 0 then E.d c.home r + E.extra c else c.fee
def delta (c : Context X) (r : X) := if c.fee = 0 then 0 else E.d c.last r
def rest (c : Context X) := if c.fee = 0 then c.reserve - E.extra c else c.reserve
def reset (g : ℕ) : Raw X := (.reset g,none)
def mask (r : X) : Online.Star.Mask :=
  if E.elig r .H2 then (if E.elig r .H3 then .both else .left) else .right
def query (c : Context X) (r : X) : Raw X :=
  (.ask c.gap r (E.mask r), mark c.gap (E.price c r))

theorem query_left (c : Context X) (r : X) :
    rx (E.query c r) = if E.elig r .H2 then some r else none := by
  by_cases a : E.elig r .H2 <;> by_cases b : E.elig r .H3 <;>
    simp [rx,query,mask,a,b,Online.Star.left]

theorem query_right (c : Context X) {r : X} (a : E.A r) :
    ry (E.query c r) = if E.elig r .H3 then some r else none := by
  rcases a with ⟨_,h⟩|⟨_,h⟩
  · by_cases b : E.elig r .H3 <;> simp [ry,query,mask,h,b,Online.Star.right]
  · by_cases b : E.elig r .H2 <;> simp [ry,query,mask,h,b,Online.Star.right]

def serveA (c : Context X) (r : X) : Context X :=
  ⟨c.stream ++ [E.query c r], c.home, r, E.price c r, E.rest c, c.span + E.delta c r, c.direct, c.gap⟩
def anchor (c : Context X) (r : X) : Context X :=
  ⟨c.stream ++ [reset (c.gap + 1)], r, r, 0, E.clear c, c.span, c.direct + E.d c.home r, c.gap + 1⟩
def step (c : Context X) (r : X) : Context X :=
  if E.A r then E.serveA c r else E.anchor c r
def run (rs : List X) := rs.foldl E.step E.init
theorem run_snoc (rs : List X) (r : X) :
    E.run (rs ++ [r]) = E.step (E.run rs) r := by simp [run]
theorem stepA {r : X} (c : Context X) (a : E.A r) : E.step c r = E.serveA c r := if_pos a
theorem stepB {r : X} (c : Context X) (a : ¬ E.A r) : E.step c r = E.anchor c r := if_neg a

def Good (c : Context X) : Prop :=
  legal c.stream ∧ (∀ q, c.stream.getLast? = some q → rb q = mark c.gap c.fee) ∧
    0 ≤ c.fee ∧ 0 ≤ c.reserve ∧ 0 ≤ c.span ∧
      (c.reserve = 0 → E.proper ∧ (c.fee = 0 → ¬ E.A c.home))

theorem extra_nn {c : Context X} (g : E.Good c) : 0 ≤ E.extra c := by
  unfold extra; split <;> linarith only [g.2.2.2.1]

theorem clear_le {c : Context X} (g : E.Good c) : E.clear c ≤ c.reserve := by
  unfold clear; split
  · exact g.2.2.2.1
  · exact le_rfl

theorem newPositive {c : Context X} (g : E.Good c) {r : X} (a : E.A r) : 0 < E.price c r := by
  unfold price
  split
  · by_cases zero : c.reserve = 0
    · obtain ⟨proper,home⟩ := g.2.2.2.2.2 zero
      have nd : 0 < E.d c.home r := lt_of_le_of_ne (E.nn _ _) (by
        intro eq
        have e := proper c.home r eq.symm
        exact home (by assumption) (e.symm ▸ a))
      exact add_pos_of_pos_of_nonneg nd (E.extra_nn g)
    · have pp : 0 < c.reserve := lt_of_le_of_ne g.2.2.2.1 (Ne.symm zero)
      apply add_pos_of_nonneg_of_pos (E.nn _ _)
      unfold extra; split
      · exact pp
      · exact half_pos pp
  · exact lt_of_le_of_ne g.2.2.1 (Ne.symm (by assumption))

theorem delta_nn (c : Context X) (r : X) : 0 ≤ E.delta c r := by
  unfold delta; split
  · exact le_rfl
  · exact E.nn _ _

private theorem extend {c : Context X} (g : E.Good c) {q : Raw X}
    (names : (rx q = none ∧ ry q = none) ↔ rb q = none)
    (adj : c.fee = 0 ∨ rb q = none ∨ mark c.gap c.fee = rb q) : legal (c.stream ++ [q]) := by
  refine ⟨?_,List.chain'_append.mpr ⟨g.1.2,List.chain'_singleton _,?_⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact g.1.1 _ h
    · obtain rfl := List.mem_singleton.mp h
      exact names
  · intro x hx y hy
    change c.stream.getLast? = some x at hx
    change some q = some y at hy
    cases hy
    rw [g.2.1 x hx]
    rcases adj with e|e
    · exact .inl (by rw [e,mark_zero])
    · exact .inr e

theorem good (rs : List X) : E.Good (E.run rs) := by
  induction rs using List.reverseRecOn with
  | nil =>
    change E.Good E.init
    exact ⟨By.closed.1,by simp [init],le_rfl,E.positive.le,le_rfl,fun z => False.elim (E.positive.ne' z)⟩
  | append_singleton rs r ih =>
    rw [run_snoc]
    by_cases a : E.A r
    · rw [stepA E _ a]
      have pos := E.newPositive ih a
      have names : (rx (E.query (E.run rs) r) = none ∧ ry (E.query (E.run rs) r) = none) ↔
          rb (E.query (E.run rs) r) = none := by
        rw [query_left,query_right _ _ a]
        rcases a with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [query,rb,h,mark_ne _ pos]
      have adj : (E.run rs).fee = 0 ∨ rb (E.query (E.run rs) r) = none ∨
          mark (E.run rs).gap (E.run rs).fee = rb (E.query (E.run rs) r) := by
        by_cases h : (E.run rs).fee = 0
        · exact .inl h
        · exact .inr (.inr (by simp [rb,query,price,h]))
      refine ⟨E.extend ih names adj,?_,pos.le,?_,add_nonneg ih.2.2.2.2.1 (E.delta_nn _ _),?_⟩
      · intro q hq
        simp only [serveA,List.getLast?_concat,Option.some.injEq] at hq
        subst q; rfl
      · change 0 ≤ E.rest (E.run rs)
        unfold rest extra
        split
        · split <;> linarith only [ih.2.2.2.1]
        · exact ih.2.2.2.1
      · intro hz
        refine ⟨?_,fun h => False.elim (pos.ne' h)⟩
        by_contra hp
        have nn : (E.run rs).reserve ≠ 0 := fun z => hp (ih.2.2.2.2.2 z).1
        change E.rest (E.run rs) = 0 at hz
        unfold rest extra at hz
        rw [if_neg hp] at hz
        split at hz <;> apply nn <;> linarith only [hz]
    · rw [stepB E _ a]
      refine ⟨E.extend (q:=reset ((E.run rs).gap + 1)) ih (by simp [reset,rx,ry,rb,Online.Star.left,Online.Star.right]) (.inr (.inl rfl)),
        ?_,le_rfl,?_,ih.2.2.2.2.1,?_⟩
      · intro q hq
        simp only [anchor,List.getLast?_concat,Option.some.injEq] at hq
        subst q; simp [rb,reset,anchor]
      · change 0 ≤ E.clear (E.run rs)
        unfold clear
        split
        · exact le_rfl
        · exact ih.2.2.2.1
      · intro hz
        refine ⟨?_, fun _ => a⟩
        by_contra hp
        change E.clear (E.run rs) = 0 at hz
        rw [clear,if_neg hp] at hz
        exact hp (ih.2.2.2.2.2 hz).1

private theorem length_sn (rs : List X) (r : X) :
    length E.d (rs ++ [r]) = length E.d rs +
      (rs.getLast?.map (fun x => E.d x r)).getD 0 := by
  induction rs with
  | nil => simp [length]
  | cons x xs ih =>
    cases xs with
    | nil => simp [length]
    | cons y ys =>
      simpa [length,List.getLast?_cons_cons,add_assoc] using congrArg (E.d x y + ·) ih

theorem span_bound (rs : List X) :
    (E.run rs).span ≤ length E.d (rs.filter (fun r => decide (E.A r))) ∧
    ((E.run rs).fee ≠ 0 → (rs.filter (fun r => decide (E.A r))).getLast? = some (E.run rs).last) := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨le_rfl,fun h => False.elim (h rfl)⟩
  | append_singleton rs r ih =>
    rw [run_snoc,List.filter_append]
    by_cases a : E.A r
    · rw [stepA E _ a]
      simp only [List.filter_cons,List.filter_nil,decide_eq_true_eq,a,if_true,List.getLast?_concat]
      refine ⟨?_,fun _ => rfl⟩
      rw [length_sn]
      apply add_le_add ih.1
      by_cases h : (E.run rs).fee = 0
      · rw [delta, if_pos h]
        cases (rs.filter (fun r => decide (E.A r))).getLast? with
        | none => exact le_rfl
        | some y => exact E.nn _ _
      · rw [delta, if_neg h,ih.2 h];exact le_rfl
    · rw [stepB E _ a]
      simpa only [List.filter_cons,List.filter_nil,decide_eq_true_eq,a,if_false,List.append_nil,anchor]
        using (show (E.run rs).span ≤ length E.d (rs.filter (fun r => decide (E.A r))) ∧
          ((0:ℝ) ≠ 0 → (rs.filter (fun r => decide (E.A r))).getLast? = some r) from
          ⟨ih.1,fun h => False.elim (h rfl)⟩)


/-- This is precisely the separation hypothesis for a genuine metric. -/
theorem proper_of_metric [MetricSpace X] (eq : ∀ x y, E.d x y = Dist.dist x y) :
    E.proper := by
  intro x y h
  rw [eq] at h
  exact dist_eq_zero.mp h

/-- The exact price at the first A-request when there is no earlier anchor. -/
theorem metric_first (proper : E.proper) (y : X) (a : E.A y) :
    (E.run [y]).fee = E.d (E.O .L) y + E.B := by
  have step0 : E.run [y] = E.step E.init y := rfl
  rw [step0,E.stepA _ a]
  simp [serveA,price,extra,init,proper]

/-- Later nonempty gaps start directly after an actual anchor. This includes
the case of arbitrarily many consecutive anchors. -/
theorem metric_after_anchor (proper : E.proper) (rs : List X) (x y : X)
    (h : ¬ E.A x) (a : E.A y) :
    (E.run (rs ++ [x] ++ [y])).fee = E.d x y := by
  rw [E.run_snoc, E.run_snoc, E.stepA _ a, E.stepB _ h]
  simp [serveA,price,extra,anchor,clear,proper]

/-- The positive price is frozen until the next anchor. -/
theorem reuse (rs : List X) (ts : List X) (hp : 0 < (E.run rs).fee)
    (ha : ∀ x ∈ ts, E.A x) : (E.run (rs ++ ts)).fee = (E.run rs).fee := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts x ih =>
    have a := ha x (by simp)
    have prev := ih (fun r hr => ha r (List.mem_append_left _ hr))
    rw [← List.append_assoc,E.run_snoc,E.stepA _ a]
    simp only [serveA,price,prev,if_neg hp.ne']

end Env
end PairBridge.Anchor
