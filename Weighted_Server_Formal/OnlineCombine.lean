import Model
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

/-!
An online combiner for Lemma 2.5. Keep the current candidate while it is
alive and affordable, including when the scale increases. At the first
positive scale or when switching, choose the first affordable survivor.
At zero cost a free survivor plays the initial point in a genuine metric.
The invariant counts affordable candidates directly.
-/

noncomputable section
namespace Online
namespace Combine

open scoped Classical

/-- The least dyadic scale at or above a positive cost. Use 0 at zero. -/
def dyadic (p : ℝ) : ℝ :=
  if h : 0 < p then (2:ℝ) ^ ((exists_mem_Ioc_zpow h one_lt_two).choose + 1) else 0

theorem dyadic_bounds {p : ℝ} (hp : 0 ≤ p) : p ≤ dyadic p ∧ dyadic p ≤ 2 * p := by
  unfold dyadic
  split
  next h =>
    obtain ⟨lo,hi⟩ := (exists_mem_Ioc_zpow h (one_lt_two : (1:ℝ) < 2)).choose_spec
    refine ⟨hi, ?_⟩
    rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_comm]
    exact mul_le_mul_of_nonneg_left lo.le (by norm_num)
  next h => constructor <;> linarith

theorem dyadic_step {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) :
    dyadic p = dyadic q ∨ 2 * dyadic p ≤ dyadic q := by
  by_cases a : 0 < p
  · have b := a.trans_le h
    let i := exists_mem_Ioc_zpow a (one_lt_two : (1:ℝ) < 2)
    let j := exists_mem_Ioc_zpow b (one_lt_two : (1:ℝ) < 2)
    have idx : i.choose ≤ j.choose := by
      by_contra! bad
      have bound := zpow_le_zpow_right₀ (one_lt_two.le : (1:ℝ) ≤ 2)
        (show j.choose + 1 ≤ i.choose by omega)
      exact (not_lt_of_ge (h.trans (j.choose_spec.2.trans bound))) i.choose_spec.1
    rw [dyadic, dif_pos a, dyadic, dif_pos b]
    change (2:ℝ) ^ (i.choose + 1) = 2 ^ (j.choose + 1) ∨
      2 * 2 ^ (i.choose + 1) ≤ 2 ^ (j.choose + 1)
    rcases idx.eq_or_lt with e|e
    · left; rw [e]
    · right
      rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ one_lt_two.le (by omega)
  · right
    rw [dyadic, dif_neg a, mul_zero]
    exact (hp.trans h).trans (dyadic_bounds (hp.trans h)).1

variable {S R : Type} {N : ℕ} (d : S → S → ℝ)
  (A : Fin N → Strategy R S) (alive : Fin N → List R → Prop)

def survivors (rs : List R) : Finset (Fin N) :=
  Finset.univ.filter (fun i => alive i rs)

def best (rs : List R) : ℝ :=
  if h : (survivors alive rs).Nonempty then
    cost d (A ((survivors alive rs).exists_min_image (fun i => cost d (A i) rs) h).choose) rs
  else 0

theorem best_spec (rs : List R) {i : Fin N} (ha : alive i rs) :
    (∃ j, alive j rs ∧ cost d (A j) rs = best d A alive rs) ∧
    best d A alive rs ≤ cost d (A i) rs := by
  have mem : i ∈ survivors alive rs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have h : (survivors alive rs).Nonempty := ⟨_,mem⟩
  let w := (survivors alive rs).exists_min_image (fun j => cost d (A j) rs) h
  rw [best, dif_pos h]
  exact ⟨⟨w.choose,(Finset.mem_filter.mp w.choose_spec.1).2,rfl⟩,w.choose_spec.2 _ mem⟩

def level (rs : List R) : ℝ := dyadic (best d A alive rs)

def pool (rs : List R) : Finset (Fin N) :=
  (survivors alive rs).filter (fun i => cost d (A i) rs ≤ level d A alive rs)

theorem mem_pool (rs : List R) (i : Fin N) :
    i ∈ pool d A alive rs ↔ alive i rs ∧ cost d (A i) rs ≤ level d A alive rs := by
  simp [pool, survivors]

def first (hN : 0 < N) (rs : List R) : Fin N :=
  if h : (pool d A alive rs).Nonempty then (pool d A alive rs).min' h else ⟨0,hN⟩

private def pickRev (hN : 0 < N) : List R → Fin N
  | [] => first d A alive hN []
  | r :: rev =>
    let i := pickRev hN rev
    if 0 < level d A alive rev.reverse ∧ i ∈ pool d A alive (rev.reverse ++ [r])
    then i else first d A alive hN (rev.reverse ++ [r])

def pick (hN : 0 < N) (rs : List R) : Fin N := pickRev d A alive hN rs.reverse

/-- The incumbent is tested against the new ceiling, even on a scale change.
While the price is zero there is no positive-cost incumbent to retain. -/
theorem pick_snoc (hN : 0 < N) (u : List R) (r : R) :
    pick d A alive hN (u ++ [r]) =
      if 0 < level d A alive u ∧ pick d A alive hN u ∈ pool d A alive (u ++ [r])
      then pick d A alive hN u else first d A alive hN (u ++ [r]) := by
  simp only [pick,List.reverse_append,List.reverse_singleton,List.singleton_append,
    pickRev,List.reverse_reverse]

def strategy (hN : 0 < N) : Strategy R S := fun rs => A (pick d A alive hN rs) rs

variable {d A alive}

theorem nn (m : Phase.DistLaws d) (a : Strategy R S) (rs : List R) :
    0 ≤ cost d a rs :=
  (m.nn _ _).trans (cost_direct m a rs)

theorem lower (m : Phase.DistLaws d) (A : Fin N → Strategy R S)
    (rs : List R) {i : Fin N} (ha : alive i rs) : 0 ≤ best d A alive rs := by
  obtain ⟨j,_,e⟩ := (best_spec d A alive rs ha).1
  exact (nn m (A j) rs).trans e.le

theorem first_spec (m : Phase.DistLaws d) (A : Fin N → Strategy R S)
    (hN : 0 < N) (rs : List R) {i : Fin N} (ha : alive i rs) :
    first d A alive hN rs ∈ pool d A alive rs := by
  obtain ⟨j,hj,e⟩ := (best_spec d A alive rs ha).1
  have h : (pool d A alive rs).Nonempty :=
    ⟨j, (mem_pool d A alive rs j).mpr ⟨hj, e.le.trans (dyadic_bounds (lower m A rs ha)).1⟩⟩
  rw [first, dif_pos h]
  exact Finset.min'_mem _ _

theorem pick_spec (m : Phase.DistLaws d) (A : Fin N → Strategy R S)
    (hN : 0 < N) (rs : List R) {i : Fin N} (ha : alive i rs) :
    pick d A alive hN rs ∈ pool d A alive rs := by
  have fresh := first_spec m A hN rs ha
  cases rs using List.reverseRecOn with
  | nil => exact fresh
  | append_singleton u r =>
    rw [pick_snoc]
    split
    next h => exact h.2
    next => exact fresh

theorem zero_play (m : Phase.DistLaws d) (apart : ∀ x y, d x y = 0 → x = y)
    {O : S} (start : ∀ i, A i [] = O) (hN : 0 < N)
    {rs : List R} {i : Fin N} (ha : alive i rs) (zero : best d A alive rs = 0) :
    strategy d A alive hN rs = O := by
  have free := ((mem_pool d A alive _ _).mp (pick_spec m A hN rs ha)).2
  simp only [level,zero,dyadic,lt_self_iff_false,dif_neg,not_false_eq_true] at free
  apply Eq.symm
  apply apart
  have direct := cost_direct m (A (pick d A alive hN rs)) rs
  rw [start] at direct
  exact le_antisymm (direct.trans free) (m.nn _ _)

theorem inc (m : Phase.DistLaws d) (a : Strategy R S) (u : List R) (r : R) :
    cost d a u ≤ cost d a (u ++ [r]) := by
  rw [cost_snoc]
  exact le_add_of_nonneg_right (m.nn _ _)

theorem step (m : Phase.DistLaws d) (A : Fin N → Strategy R S)
    (perm : ∀ i u r, alive i (u ++ [r]) → alive i u)
    (u : List R) (r : R) {i : Fin N} (ha : alive i (u ++ [r])) :
    level d A alive u = level d A alive (u ++ [r]) ∨
    2 * level d A alive u ≤ level d A alive (u ++ [r]) := by
  obtain ⟨j,hj,e⟩ := (best_spec d A alive _ ha).1
  apply dyadic_step (lower m A u (perm _ _ r ha))
  exact (best_spec d A alive u (perm _ _ r hj)).2.trans ((inc m _ u r).trans e.le)

theorem shrink (m : Phase.DistLaws d) (A : Fin N → Strategy R S)
    (perm : ∀ i u r, alive i (u ++ [r]) → alive i u)
    (u : List R) (r : R) (same : level d A alive u = level d A alive (u ++ [r])) :
    pool d A alive (u ++ [r]) ⊆ pool d A alive u := by
  intro i hi
  obtain ⟨ha,hb⟩ := (mem_pool _ _ _ _ _).mp hi
  exact (mem_pool _ _ _ _ _).mpr ⟨perm _ _ r ha, (inc m _ u r).trans (hb.trans same.ge)⟩

/-- The available credit for the remaining runs is twice the scale per
affordable survivor. Subtracting the active candidate's spending pays for
all moves that copy that candidate. -/
def Account (D p L : ℝ) (k n : ℕ) : Prop :=
  D + 2 * L * k ≤ 4 * L * n + p

theorem paid {D p L : ℝ} {k n : ℕ} (h : Account D p L k n)
    (nnL : 0 ≤ L) (hp : p ≤ L) (live : 0 < k) : D + p ≤ 4 * L * n := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast live
  have hl := mul_le_mul_of_nonneg_left hk nnL
  unfold Account at h
  linarith

theorem grow {D p L D' p' L' : ℝ} {k n k' : ℕ}
    (h : Account D p L k n) (nnL : 0 ≤ L) (hp : p ≤ L) (live : 0 < k)
    (incL : 2 * L ≤ L') (cap : k' ≤ n)
    (trip : D' ≤ D + (p + p')) : Account D' p' L' k' n := by
  have nnL' : 0 ≤ L' := by linarith
  have hk : (k':ℝ) ≤ n := by exact_mod_cast cap
  have a := mul_le_mul_of_nonneg_left hk nnL'
  have b := mul_le_mul_of_nonneg_right incL (Nat.cast_nonneg (α:=ℝ) n)
  have c := paid h nnL hp live
  unfold Account
  linarith

theorem changePick {D p L D' p' : ℝ} {k n k' : ℕ}
    (h : Account D p L k n) (nnL : 0 ≤ L) (hp : p ≤ L)
    (drop : k' < k) (trip : D' ≤ D + (p + p')) : Account D' p' L k' n := by
  have hk : (k':ℝ) + 1 ≤ k := by exact_mod_cast drop
  have hL := mul_le_mul_of_nonneg_left hk nnL
  unfold Account at *
  linarith

theorem keepPick {D p L : ℝ} {k n : ℕ}
    (h : Account D p L k n) (u : ℝ) : Account (D + u) (p + u) L k n := by
  unfold Account at *
  linarith

theorem poolBound (s : Finset (Fin N)) : s.card ≤ N := by
  simpa only [Fintype.card_fin] using s.card_le_univ

theorem level_nn (m : Phase.DistLaws d) (A : Fin N → Strategy R S) (rs : List R)
    {i : Fin N} (ha : alive i rs) : 0 ≤ level d A alive rs :=
  let h := lower m A rs ha
  h.trans (dyadic_bounds h).1

theorem trip (m : Phase.DistLaws d) {O : S} (A : Fin N → Strategy R S)
    (start : ∀ i, A i [] = O) (alive : Fin N → List R → Prop)
    (hN : 0 < N) (u : List R) (r : R) :
    let B := strategy d A alive hN
    let j := pick d A alive hN
    cost d B (u ++ [r]) ≤ cost d B u + (cost d (A (j u)) u +
      cost d (A (j (u ++ [r]))) (u ++ [r])) := by
  intro B j
  rw [cost_snoc]
  apply add_le_add_left
  apply (m.tri _ O _).trans
  apply add_le_add
  · rw [m.sym, ← start (j u)]
    exact cost_direct m (A (j u)) u
  · rw [← start (j (u ++ [r]))]
    exact cost_direct m (A (j (u ++ [r]))) (u ++ [r])

theorem invariant (m : Phase.DistLaws d) {O : S} (hN : 0 < N)
    (A : Fin N → Strategy R S) (start : ∀ i, A i [] = O)
    (perm : ∀ i u r, alive i (u ++ [r]) → alive i u)
    (rs : List R) {i : Fin N} (ha : alive i rs) :
    Account (cost d (strategy d A alive hN) rs)
      (cost d (A (pick d A alive hN rs)) rs)
      (level d A alive rs) (pool d A alive rs).card N := by
  induction rs using List.reverseRecOn with
  | nil =>
    have hbest : best d A alive [] = 0 :=
      le_antisymm (best_spec d A alive [] ha).2 (lower m A [] ha)
    simp [Account, level, hbest, dyadic]
  | append_singleton u r ih =>
    have ha0 := perm i u r ha
    have prev := ih ha0
    have old := pick_spec m A hN u ha0
    have hp := ((mem_pool d A alive _ _).mp old).2
    have nnL := level_nn m A _ ha0
    have via := trip m A start alive hN u r
    rcases step m A perm u r ha with same|big
    · by_cases pos : 0 < level d A alive u
      case neg =>
        exact grow prev nnL hp (Finset.card_pos.mpr ⟨_,old⟩)
          (by rw [←same]; linarith) (poolBound _) via
      have sub := shrink m A perm u r same
      rw [← same]
      by_cases eq : pool d A alive (u ++ [r]) = pool d A alive u
      · have fixed : pick d A alive hN (u ++ [r]) = pick d A alive hN u := by
          rw [pick_snoc,if_pos ⟨pos,eq.symm ▸ old⟩]
        rw [eq, cost_snoc, cost_snoc]
        simp only [strategy, fixed]
        exact keepPick prev _
      · exact changePick prev nnL hp (Finset.card_lt_card (ssubset_of_subset_of_ne sub eq)) via
    · exact grow prev nnL hp (Finset.card_pos.mpr ⟨_,old⟩) big (poolBound _) via

end Combine

/-- Lemma 2.5. A single prefix-dependent state serves whenever any candidate
survives. Its cumulative cost is bounded against every survivor simultaneously.
The live predicates are allowed to depend on the whole prefix and only need
to be closed under taking prefixes. -/
theorem combine {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop} {O : S} {N : ℕ}
    (m : Phase.DistLaws d) (hN : 0 < N) (A : Fin N → Strategy R S)
    (alive : Fin N → List R → Prop) (valid : ∀ i, Valid hit (alive i) O (A i))
    (permanent : ∀ i u r, alive i (u ++ [r]) → alive i u) :
    ∃ B, Valid hit (fun rs => ∃ i, alive i rs) O B ∧
      ∀ rs i, alive i rs → cost d B rs ≤ 8 * (N : ℝ) * cost d (A i) rs := by
  refine ⟨Combine.strategy d A alive hN, ⟨(valid _).1, ?_⟩, ?_⟩
  · rintro rs r ⟨i,ha⟩
    exact (valid _).2 _ _ ((Combine.mem_pool _ _ _ _ _).mp (Combine.pick_spec m A hN _ ha)).1
  · intro rs i ha
    have inv := Combine.invariant m hN A (fun j => (valid j).1) permanent rs ha
    have live := Combine.pick_spec m A hN rs ha
    have affordable := ((Combine.mem_pool _ _ _ _ _).mp live).2
    have base := Combine.paid inv (Combine.level_nn m A rs ha) affordable
      (Finset.card_pos.mpr ⟨_,live⟩)
    have paid := (le_add_of_nonneg_right (cost_nonneg m _ _)).trans base
    have scale : Combine.level d A alive rs ≤ 2 * cost d (A i) rs :=
      (Combine.dyadic_bounds (Combine.lower m A _ ha)).2.trans
        (mul_le_mul_of_nonneg_left (Combine.best_spec _ _ _ _ ha).2 (by norm_num))
    refine paid.trans ?_
    linarith only [mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) N)]

end Online
