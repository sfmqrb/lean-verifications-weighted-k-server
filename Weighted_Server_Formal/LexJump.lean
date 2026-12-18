import Product
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
Remark 2.3, local phase tests and jumps. The coordinate order is fixed.
Each rank is the position of the point's *first occurrence*, with the
initial point prepended. Empty and singleton coordinate requests are the
paper's case. The proof also permits ordered finite lists of points.
-/

noncomputable section
namespace Online.LexJump
open Phase
open scoped Classical
variable {I R : Type} {X : I → Type}

abbrev State (X : I → Type) := (i : I) → X i
abbrev Names (X : I → Type) := (i : I) → List (X i)
abbrev Space (X : I → Type) := (i : I) → X i → X i → ℝ

def known (U : R → Names X) (O : State X) (rs : List R) : Names X :=
  fun i => O i :: rs.flatMap (fun r => U r i)

def InGrid (L : Names X) (x : State X) := ∀ i, x i ∈ L i

def Covers (L : Names X) (ws : List (State X → Prop)) :=
  ∀ p ∈ ws, ∃ u : Names X, p = productHit u ∧ ∀ i, u i ⊆ L i

def Agree (L : Names X) (d e : Space X) :=
  ∀ i, ∀ x ∈ L i, ∀ y ∈ L i, d i x y = e i x y

variable {U : R → Names X} {L : Names X} {O x y z : State X} {d e : Space X}
  {ws : List (State X → Prop)} {rs : List R} {g h : State X → ℝ}

theorem origin (U : R → Names X) (O : State X) (rs : List R) :
    InGrid (known U O rs) O := fun _ => List.mem_cons_self

theorem names (U : R → Names X) (O : State X) (rs : List R) :
    Covers (known U O rs) (rs.map (fun r => productHit (U r))) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨U r,rfl,fun i _ ha => List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨r,hr,ha⟩)⟩

theorem Agree.symm (h : Agree L d e) : Agree L e d :=
  fun i _ ha _ hb => (h i _ ha _ hb).symm

variable [Fintype I]

theorem Agree.dist (h : Agree L d e) (hx : InGrid L x) (hy : InGrid L y) :
    productDist d x y = productDist e x y :=
  Finset.sum_congr rfl (fun i _ => h i _ (hx i) _ (hy i))

/-- Starting at a known x, go to the initial y of a virtual route, then
follow the route. Instead we can change only a serving coordinate on each
request. Its value is known and the charge up to the final service can
therefore be computed even in a second metric agreeing only on the grid.
The last move to the arbitrary terminal z uses the original metric. -/
private theorem shortcutAux (m : ∀ i, DistLaws (d i)) (same : Agree L d e)
    {t : ℝ} (p : Path (productDist d) y ws z t) (cover : Covers L ws) (hx : InGrid L x) :
    ∃ q u, InGrid L q ∧ Path (productDist e) x ws q u ∧ IsLastService ws q ∧
      (ws = [] → q = x) ∧ u + productDist d q z ≤ productDist d x y + t := by
  induction p generalizing x with
  | idle y =>
    exact ⟨x,0,hx,.idle _,(fun _ h => by cases h),fun _ => rfl,by simp⟩
  | @move a b z ws t _ ih =>
    obtain ⟨q,u,hq,route,last,n,le⟩ := ih cover hx
    exact ⟨q,u,hq,route,last,n,by linarith [(productMetric m).tri x a b]⟩
  | @hit a z ws r t hr _ ih =>
    obtain ⟨v,rfl,hv⟩ := cover r List.mem_cons_self
    obtain ⟨i,hi⟩ := hr
    let b := Function.update x i (a i)
    have hb : InGrid L b := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [b,Function.update_self] using hv i hi
      · simpa only [b,Function.update_of_ne h] using hx j
    have serves : productHit v b := ⟨i,by simpa only [b,Function.update_self] using hi⟩
    have split : productDist e x b + productDist d b a = productDist d x a := by
      rw [←same.dist hx hb]
      unfold productDist
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [b,Function.update_self,(m i).zero,add_zero]
      · simp only [b,Function.update_of_ne h,(m j).zero,zero_add]
    obtain ⟨q,u,hq,route,last,n,le⟩ := ih
      (fun p hp => cover p (List.mem_cons_of_mem _ hp)) hb
    refine ⟨q,_,hq,.move (.hit serves route),?_,by simp,by linarith⟩
    intro s hs
    cases ws with
    | nil =>
      have eq : productHit v = s := Option.some.inj hs
      rw [←eq,n rfl]
      exact serves
    | cons p ps => exact last s (by rwa [List.getLast?_cons_cons] at hs)

theorem shortcut (m : ∀ i, DistLaws (d i)) (same : Agree L d e)
    (cover : Covers L ws) (hx : InGrid L x)
    {t : ℝ} (p : Path (productDist d) x ws z t) :
    ∃ q u, InGrid L q ∧ Path (productDist e) x ws q u ∧ IsLastService ws q ∧
      u + productDist d q z ≤ t := by
  obtain ⟨q,u,hq,route,last,_,le⟩ := shortcutAux m same p cover hx
  rw [(productMetric m).zero,zero_add] at le
  exact ⟨q,u,hq,route,last,le⟩

private theorem work_le (m : ∀ i, DistLaws (d i)) (same : Agree L d e)
    (cover : Covers L ws) (hx : InGrid L x) (hz : InGrid L z)
    (a : Work (productDist d) x ws g) (b : Work (productDist e) x ws h) : h z ≤ g z := by
  obtain ⟨q,u,hq,p,_,le⟩ := shortcut m same cover hx (a z).1
  have step : Path (productDist e) q [] z (productDist e q z + 0) := .move (.idle z)
  have path := p.join step
  rw [List.append_nil,add_zero,←same.dist hq hz] at path
  exact ((b z).2 _ path).trans le

theorem work_eq (m : ∀ i, DistLaws (d i)) (n : ∀ i, DistLaws (e i))
    (same : Agree L d e) (cover : Covers L ws) (hx : InGrid L x) (hz : InGrid L z)
    (a : Work (productDist d) x ws g) (b : Work (productDist e) x ws h) : g z = h z :=
  le_antisymm (work_le n same.symm cover hx hz b a) (work_le m same cover hx hz a b)

private theorem opt_le (m : ∀ i, DistLaws (d i)) (same : Agree L d e)
    (cover : Covers L ws) (hx : InGrid L x)
    {P Q : ℝ} (a : Opt (productDist d) x ws P) (b : Opt (productDist e) x ws Q) : Q ≤ P := by
  obtain ⟨z,path⟩ := a.1
  obtain ⟨q,u,_,p,_,le⟩ := shortcut m same cover hx path
  exact (b.2 q u p).trans ((le_add_of_nonneg_right ((productMetric m).nn _ _)).trans le)

/-- The phase optimum used in the refusal test is local, even if the
class of allowed paths includes arbitrary unrevealed points. -/
theorem opt_eq (m : ∀ i, DistLaws (d i)) (n : ∀ i, DistLaws (e i))
    (same : Agree L d e) (cover : Covers L ws) (hx : InGrid L x)
    {P Q : ℝ} (a : Opt (productDist d) x ws P) (b : Opt (productDist e) x ws Q) : P = Q :=
  le_antisymm (opt_le n same.symm cover hx b a) (opt_le m same cover hx a b)

variable [LinearOrder I]

omit [Fintype I] [LinearOrder I] in
def rank (L : Names X) (x : State X) : Lex (I → ℕ) :=
  toLex (fun i => (L i).idxOf (x i))

omit [Fintype I] [LinearOrder I] in
theorem rank_inj (hx : InGrid L x) (hy : InGrid L y) (eq : rank L x = rank L y) : x = y := by
  funext i
  exact (List.idxOf_inj (hx i) (hy i)).mp (congrFun (congrArg ofLex eq) i)

def First (L : Names X) (f : State X → ℝ) (q : State X) :=
  InGrid L q ∧ (∀ z, InGrid L z → f q ≤ f z) ∧
  ∀ z, InGrid L z → f z = f q → rank L q ≤ rank L z

theorem first_exists (hx : InGrid L x) (f : State X → ℝ) : ∃ q, First L f q := by
  let grid := Fintype.piFinset (fun i => (L i).toFinset)
  have mem (z : State X) : z ∈ grid ↔ InGrid L z := by
    simp only [grid,Fintype.mem_piFinset,List.mem_toFinset,InGrid]
  obtain ⟨a,ha,best⟩ := grid.exists_min_image f ⟨x,(mem x).mpr hx⟩
  let ties := grid.filter (fun z => f z = f a)
  obtain ⟨q,hq,first⟩ := ties.exists_min_image (rank L) ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨inGrid,eq⟩ := Finset.mem_filter.mp hq
  exact ⟨q,(mem q).mp inGrid,fun z hz => eq.trans_le (best z ((mem z).mpr hz)),
    fun z hz e => first z (Finset.mem_filter.mpr ⟨(mem z).mpr hz,e.trans eq⟩)⟩

omit [Fintype I] in
theorem first_unique (a : First L g x) (b : First L h y)
    (eq : ∀ z, InGrid L z → g z = h z) : x = y := by
  have le := a.2.1 y b.1
  have ge := b.2.1 x a.1
  rw [←eq y b.1,←eq x a.1] at ge
  have e := le_antisymm le ge
  exact rank_inj a.1 b.1 (le_antisymm (a.2.2 _ b.1 e.symm)
    (b.2.2 _ a.1 (by rw [←eq x a.1,←eq y b.1,e])))

def objective (d : Space X) (l : Scale ℝ) (g : State X → ℝ) (b z : State X) :=
  g z + l (productDist d b z)

def jump (U : R → Names X) (O : State X) (rs : List R)
    (d : Space X) (l : Scale ℝ) (g : State X → ℝ) (b : State X) :=
  (first_exists (origin U O rs) (objective d l g b)).choose

variable {l α β : Scale ℝ} {b : State X}

theorem jump_first : First (known U O rs) (objective d l g b) (jump U O rs d l g b) :=
  (first_exists (origin U O rs) _).choose_spec

/- Strict contraction follows from the paper's parameter identities. -/
omit [Fintype I] [LinearOrder I] in
theorem shrink (laws : Laws α β l) {v : ℝ} (pos : 0 < v) : l v < v := by
  have h := β.mono (five_large pos.le)
  rw [laws.beta,twice] at h
  linarith [laws.parameters v,α.nn (add_nonneg pos.le pos.le)]

omit [LinearOrder I] in
theorem shortcut_objective (m : ∀ i, DistLaws (d i)) (laws : Laws α β l)
    (cover : Covers L ws) (hx : InGrid L x) (a : Work (productDist d) x ws g)
    (b z : State X) :
    ∃ q, InGrid L q ∧ IsLastService ws q ∧ objective d l g b q ≤ objective d l g b z ∧
      (objective d l g b z ≤ objective d l g b q → productDist d q z = 0) := by
  obtain ⟨q,u,hq,path,last,le⟩ := shortcut m
    (show Agree L d d from fun _ _ _ _ _ => rfl) cover hx (a z).1
  have nn := (productMetric m).nn q z
  have pay := (a q).2 u path
  have tri := l.mono ((productMetric m).tri b z q)
  rw [l.add,(productMetric m).sym z q] at tri
  refine ⟨q,hq,last,?_⟩
  unfold objective
  rcases nn.eq_or_lt with eq | pos
  · rw [←eq,l.zero] at tri
    exact ⟨by linarith,fun _ => eq.symm⟩
  · have h := shrink laws pos
    exact ⟨by linarith,fun _ => by linarith⟩

/-- The lexicographic choice on the finite grid is a global minimizer
and a last service state. In an actual metric, all ties occur on the grid. -/
theorem jump_spec (m : ∀ i, DistLaws (d i))
    (sep : ∀ x y, productDist d x y = 0 → x = y)
    (laws : Laws α β l)
    (a : Work (productDist d) O (rs.map (fun r => productHit (U r))) g)
    (b : State X) :
    let q := jump U O rs d l g b
    InGrid (known U O rs) q ∧ IsLastService (rs.map (fun r => productHit (U r))) q ∧
      (∀ z, objective d l g b q ≤ objective d l g b z) ∧
      ∀ z, objective d l g b z = objective d l g b q →
        InGrid (known U O rs) z ∧ rank (known U O rs) q ≤ rank (known U O rs) z := by
  let q := jump U O rs d l g b
  have first : First (known U O rs) (objective d l g b) q := jump_first
  have short := shortcut_objective m laws (names U O rs) (origin U O rs) a b
  have best (z : State X) : objective d l g b q ≤ objective d l g b z := by
    obtain ⟨w,hw,_,pay,_⟩ := short z
    exact (first.2.1 _ hw).trans pay
  have tie (z : State X) (eq : objective d l g b z = objective d l g b q) :
      InGrid (known U O rs) z ∧ IsLastService (rs.map (fun r => productHit (U r))) z := by
    obtain ⟨w,hw,last,_,close⟩ := short z
    rw [←sep _ _ (close (eq.trans_le (best w)))]
    exact ⟨hw,last⟩
  exact ⟨first.1,(tie q rfl).2,best,fun z hz =>
    ⟨(tie z hz).1,first.2.2 _ (tie z hz).1 hz⟩⟩

/-- Changes to *any* unrevealed distances leave the selected jump invariant. -/
theorem jump_eq (m : ∀ i, DistLaws (d i)) (n : ∀ i, DistLaws (e i))
    (same : Agree (known U O rs) d e) (hb : InGrid (known U O rs) b)
    (a : Work (productDist d) O (rs.map (fun r => productHit (U r))) g)
    (c : Work (productDist e) O (rs.map (fun r => productHit (U r))) h) (l : Scale ℝ) :
    jump U O rs d l g b = jump U O rs e l h b := by
  apply first_unique jump_first jump_first
  intro z hz
  unfold objective
  rw [work_eq m n same (names U O rs) (origin U O rs) hz a c,same.dist hb hz]

end Online.LexJump
