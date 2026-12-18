import FlowCost
import Orbit
import Mathlib.Data.List.Permutation

/-! Explicit codebooks for the two orbit reductions in Section 3.
A selected permutation requires a distinct full word in the general case,
but only a distinct position of the designated heavy label in the second.
The endpoint hypothesis uses the true minimum over weight-preserving
permutations, including when all weights agree. -/
noncomputable section
namespace FlowCodes
open Online
variable {I X : Type} [Fintype I]

theorem align [DecidableEq I] (h : I) (ts : List Nat) (a b : Nat → I)
    (pa : (ts.map a).Perm (Finset.univ : Finset I).toList)
    (pb : (ts.map b).Perm (Finset.univ : Finset I).toList)
    (same : (ts.map a).idxOf h = (ts.map b).idxOf h) :
    ∃ π : Equiv.Perm I, π h = h ∧ ∀ t ∈ ts, π (a t) = b t := by
  have ha (i : I) : i ∈ ts.map a := pa.mem_iff.mpr (by simp)
  have hb (i : I) : i ∈ ts.map b := pb.mem_iff.mpr (by simp)
  have na := pa.nodup_iff.mpr (Finset.nodup_toList _)
  have nb := pb.nodup_iff.mpr (Finset.nodup_toList _)
  have bound (i : I) : (ts.map a).idxOf i < (ts.map b).length := by
    rw [pb.length_eq,←pa.length_eq]
    exact List.idxOf_lt_length (ha i)
  let f := fun i => (ts.map b)[(ts.map a).idxOf i]'(bound i)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro x y eq
    exact (List.idxOf_inj (ha x) (ha y)).mp (nb.getElem_inj_iff.mp eq)
  refine ⟨Equiv.ofBijective f bij,?_,?_⟩
  · change f h = h
    unfold f
    simp only [same,List.getElem_idxOf]
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
    have hi : j < (ts.map a).length := by simpa using hj
    have eq : (ts.map a).idxOf (a ts[j]) = j := by
      have := List.idxOf_getElem na j hi
      rw [List.getElem_map] at this
      exact this
    change f (a ts[j]) = b ts[j]
    simp [f,eq]

theorem general (D : X → X → ℝ) (d : Phase.DistLaws D) (w : I → ℝ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (rs : List X)
    (start last : Nat → I → X) (bill : Nat → ℝ)
    (paths : ∀ j < (Fintype.card I).factorial + 1,
      Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j))
    (P : ℝ) (free : freeCost (weighted (fun _ : Fin (Fintype.card I - 1) => 1) D) serves rs P)
    (twoI : 2 ≤ Fintype.card I)
    (sep : ∀ j < (Fintype.card I).factorial + 1, ∀ l < (Fintype.card I).factorial + 1, j < l →
      bill j + bill l < orbit w D (last j) (last l)) :
    w₀ * P ≤ Phase.sum bill ((Fintype.card I).factorial + 1) := by
  classical
  apply FlowCost.splice D d w w₀ hw₀ low rs _ start last bill paths P free twoI id
    (Finset.univ : Finset I).toList.permutations (fun _ p => List.mem_permutations.mpr p)
    (by have := Nat.factorial_pos (Fintype.card I); omega) (by simp [List.length_permutations])
  intro j hj l hl jl ts _ a b _ _ same
  exact ⟨Equiv.refl I,fun _ => rfl,List.map_inj_left.mp same,
    (sep j hj l hl jl).trans_le (orbit_le w D _ _)⟩

theorem heavy (D : X → X → ℝ) (d : Phase.DistLaws D) (w : I → ℝ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (rs : List X)
    (start last : Nat → I → X) (bill : Nat → ℝ)
    (paths : ∀ j < Fintype.card I + 1,
      Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j))
    (P : ℝ) (free : freeCost (weighted (fun _ : Fin (Fintype.card I - 1) => 1) D) serves rs P)
    (twoI : 2 ≤ Fintype.card I)
    (sep : ∀ j < Fintype.card I + 1, ∀ l < Fintype.card I + 1, j < l →
      bill j + bill l < orbit w D (last j) (last l))
    (h : I) (light : ∀ i : I, i ≠ h → w i = w₀) :
    w₀ * P ≤ Phase.sum bill (Fintype.card I + 1) := by
  classical
  refine FlowCost.splice D d w w₀ hw₀ low rs _ start last bill paths P free twoI
    (fun p => p.idxOf h) (List.range (Fintype.card I)) ?_ (by omega) (by simp) ?_
  · intro p perm
    have hh : h ∈ p := perm.mem_iff.mpr (by simp)
    have bound := List.idxOf_lt_length hh
    rw [perm.length_eq,Finset.length_toList,Finset.card_univ] at bound
    exact List.mem_range.mpr bound
  · intro j hj l hl jl ts _ a b pa pb same
    obtain ⟨π,fix,matchLabels⟩ := align h ts a b pa pb same
    have hw : ∀ i, w (π i) = w i := by
      intro i
      by_cases eq : i = h
      · rw [eq,fix]
      · have ne : π i ≠ h := fun e => eq (π.injective (e.trans fix.symm))
        rw [light _ ne,light _ eq]
    exact ⟨π,hw,matchLabels,(sep j hj l hl jl).trans_le (orbit_le_perm w D _ _ _ hw)⟩

end FlowCodes
