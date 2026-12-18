import WalkerPaper

/-!
The four requests in the introduction. A server visiting both pairs travels
at least V + 1. In every other solution each server covers a whole pair.
All intermediate locations and both initial positions are unrestricted.
-/
noncomputable section
namespace Paper.ExampleGap
open PairBridge Online

def requests (V : ℝ) := [0, 1, V + 2, V + 3]

private def place (x y : ℝ) : Pair ℝ := fun i => if i then y else x

private def plan (V : ℝ) :=
  [place 0 (V+2), place 1 (V+2), place 1 (V+2), place 1 (V+3)]

private theorem service (V : ℝ) : List.Forall₂ serves (requests V) (plan V) :=
  .cons ⟨false,rfl⟩ (.cons ⟨false,rfl⟩ (.cons ⟨true,rfl⟩ (.cons ⟨true,rfl⟩ .nil)))

private theorem price (V W : ℝ) : walkerCost W (plan V) = 1 + W := by
  norm_num [walkerCost,plan,place,length,Real.dist_eq,show V+2-(V+3) = -1 by ring]

private theorem span (a b c d : ℝ) :
    let s := length dist [a,b,c,d]
    b - a ≤ s ∧ c - a ≤ s ∧ c - b ≤ s ∧ d - a ≤ s ∧ d - c ≤ s ∧ 0 ≤ s := by
  simp only [length, Real.dist_eq]
  have p := neg_le_abs (a-b)
  have q := neg_le_abs (b-c)
  have r := neg_le_abs (c-d)
  have i := abs_nonneg (a-b)
  have j := abs_nonneg (b-c)
  have k := abs_nonneg (c-d)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem lower {V W : ℝ} (hw : 1 ≤ W) (hv : W ≤ V)
    {cs : List (Pair ℝ)} (h : List.Forall₂ serves (requests V) cs) :
    1 + W ≤ walkerCost W cs := by
  unfold requests at h
  obtain ⟨a, ys, ⟨i, hi⟩, h1, rfl⟩ := List.forall₂_cons_left_iff.mp h
  obtain ⟨b, zs, ⟨j, hj⟩, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain ⟨c, ws, ⟨k, hk⟩, h3, rfl⟩ := List.forall₂_cons_left_iff.mp h2
  obtain ⟨d, ts, ⟨l, hl⟩, h4, rfl⟩ := List.forall₂_cons_left_iff.mp h3
  cases h4
  let L (u : Bool) := length dist [a u, b u, c u, d u]
  have bounds (u : Bool) := span (a u) (b u) (c u) (d u)
  change 1 + W ≤ L false + W * L true
  by_contra! small
  have short (u : Bool) : L u < 1 + W := by
    have x : 0 ≤ L false := (bounds false).2.2.2.2.2
    have y : 0 ≤ L true := (bounds true).2.2.2.2.2
    have z := le_mul_of_one_le_left y hw
    cases u <;> linarith only [x,y,z,small]
  have ik : i ≠ k := by
    rintro rfl
    have t : c i - a i ≤ L i := (bounds i).2.1
    rw [hi,hk] at t
    linarith only [t,short i,hv]
  have jk : j ≠ k := by
    rintro rfl
    have t : c j - b j ≤ L j := (bounds j).2.2.1
    rw [hj,hk] at t
    linarith only [t,short j,hv]
  have il : i ≠ l := by
    rintro rfl
    have t : d i - a i ≤ L i := (bounds i).2.2.2.1
    rw [hi,hl] at t
    linarith only [t,short i,hv]
  have ij : i = j := (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j) i j k ik jk
  have kl : k = l := (by decide : ∀ i k l : Bool, i ≠ k → i ≠ l → k = l) i k l ik il
  subst j l
  have left : 1 ≤ L i := by
    have t : b i - a i ≤ L i := (bounds i).1
    rw [hi,hj] at t
    simpa using t
  have right : 1 ≤ L k := by
    have t : d k - c k ≤ L k := (bounds k).2.2.2.2.1
    rw [hk,hl] at t
    linarith only [t]
  have both (u : Bool) : 1 ≤ L u := by
    have : u = i ∨ u = k := (by decide : ∀ i k u : Bool, i ≠ k → u = i ∨ u = k) i k u ik
    exact this.elim (fun e => e.symm ▸ left) (fun e => e.symm ▸ right)
  exact (not_lt.mpr (add_le_add (both false)
    (le_mul_of_one_le_right (zero_le_one.trans hw) (both true)))) small

theorem walker {V W : ℝ} (hw : 1 ≤ W) (hv : W ≤ V) :
    WalkerOpt W (requests V) (1 + W) :=
  ⟨⟨plan V, service V, price V W⟩, fun _ h => lower hw hv h⟩

private def reindex (x : Fin 2 → ℝ) : Pair ℝ := x ∘ finTwoEquiv.symm

private lemma reindex_price (x y : Fin 2 → ℝ) :
    weighted (fun _ => 1) dist x y = two (walkerMetric ℝ) 1 1 (reindex x) (reindex y) := by
  have e : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [weighted,e,Finset.sum_insert (by decide),Finset.sum_singleton]
  rfl

private lemma reindex_serves {rs : List ℝ} {cs : List (Fin 2 → ℝ)}
    (h : List.Forall₂ serves rs cs) :
    List.Forall₂ serves rs (cs.map reindex) := by
  induction h with
  | nil => exact .nil
  | @cons r x rs xs serve _ ih =>
    obtain ⟨i,hi⟩ := serve
    exact .cons ⟨finTwoEquiv i, by simp [reindex,hi]⟩ ih

private lemma reindex_walk (x : Fin 2 → ℝ) (cs : List (Fin 2 → ℝ)) :
    walk (weighted (fun _ => 1) dist) x cs =
    walk (two (walkerMetric ℝ) 1 1) (reindex x) (cs.map reindex) := by
  induction cs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [walk,List.map_cons,walk,reindex_price, ih]

private lemma unit_cost {V : ℝ} (hv : 1 ≤ V) :
    FL dist 2 (requests V) 2 := by
  have law := two_laws (walkerMetric ℝ) 1 1 zero_le_one zero_le_one
  have md : Phase.DistLaws (dist : ℝ → ℝ → ℝ) :=
    ⟨fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩
  have m := weighted_laws md (fun _ : Fin 2 => zero_le_one)
  apply (free_iff_route m).mpr
  constructor
  · let p (x y : ℝ) := place x y ∘ finTwoEquiv
    refine ⟨p 0 (V+2),[p 0 (V+2),p 1 (V+2),p 1 (V+2),p 1 (V+3)],
      .cons ⟨0,rfl⟩ (.cons ⟨0,rfl⟩ (.cons ⟨1,rfl⟩ (.cons ⟨1,rfl⟩ .nil))),?_⟩
    rw [reindex_walk,List.map_cons,walk,law.zero,zero_add,←length_walk]
    rw [RealWalker.pair_length]
    change walkerCost 1 (plan V) = 2
    rw [price]
    norm_num
  · intro x cs h
    rw [reindex_walk]
    apply le_trans _ (length_drop law _ _)
    rw [RealWalker.pair_length]
    have a := lower le_rfl hv (reindex_serves h)
    norm_num at a
    exact a

/-- With the middle weight retained, the cost is V+1 instead of 2.
Both benchmarks minimize over all free starting positions on the real line. -/
theorem four_requests (V : ℝ) (hv : 1 ≤ V) :
    FL dist 2 [0,1,V+2,V+3] 2 ∧ WalkerOpt V [0,1,V+2,V+3] (V+1) := by
  refine ⟨unit_cost hv,?_⟩
  rw [add_comm V 1]
  exact walker hv le_rfl

end Paper.ExampleGap
