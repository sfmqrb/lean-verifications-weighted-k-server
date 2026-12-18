import FlowCodes
import Mathlib.GroupTheory.Index

/-! Counting and distances for an arbitrary subgroup of permutations.
Cosets are left cosets. Normality of the subgroup is not needed. -/
noncomputable section
namespace FlowGroup
open Online

variable {I X : Type} [Fintype I] (G : Subgroup (Equiv.Perm I))

theorem count :
    Nat.card (Equiv.Perm I ⧸ G) = (Fintype.card I).factorial / Nat.card G := by
  classical
  have eq := G.index_mul_card
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card (α:=Equiv.Perm I),
    Fintype.card_perm] at eq
  rw [←eq,Nat.mul_div_cancel _ (show 0 < Nat.card G from Nat.card_pos)]

variable (w : I → ℝ) (D : X → X → ℝ) (x y : I → X)

private theorem minimum :
    ∃ π : G, ∀ ρ : G, weighted w D x (y ∘ π.val) ≤ weighted w D x (y ∘ ρ.val) := by
  classical
  let ps := (Finset.univ : Finset G).toList
  have mem (π : G) : π ∈ ps := by simp [ps]
  obtain ⟨π,_,best⟩ := Phase.gated_min_list le_total ps (List.ne_nil_of_mem (mem 1))
    (fun π => weighted w D x (y ∘ π.val))
  exact ⟨π,fun ρ => best ρ (mem ρ)⟩

def dist : ℝ := weighted w D x (y ∘ (minimum G w D x y).choose.val)

theorem attained :
    ∃ π : Equiv.Perm I, π ∈ G ∧ dist G w D x y = weighted w D x (y ∘ π) :=
  ⟨_,(minimum G w D x y).choose.property,rfl⟩

theorem le_perm (π : Equiv.Perm I) (h : π ∈ G) :
    dist G w D x y ≤ weighted w D x (y ∘ π) :=
  (minimum G w D x y).choose_spec ⟨π,h⟩

theorem le : dist G w D x y ≤ weighted w D x y := le_perm G w D x y 1 G.one_mem

theorem ge_orbit (preserves : ∀ π ∈ G, ∀ i, w (π i) = w i) :
    orbit w D x y ≤ dist G w D x y := by
  obtain ⟨π,hπ,h⟩ := attained G w D x y
  rw [h]
  exact orbit_le_perm _ _ _ _ _ (preserves π hπ)


theorem edge (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) (π : Equiv.Perm I) (hp : π ∈ G) :
    ∃ ρ : Equiv.Perm I, ρ ∈ G ∧ dist G w D x y = weighted w D (x ∘ π) (y ∘ ρ) := by
  obtain ⟨ρ,hρ,eq⟩ := attained G w D x y
  let f : Relab w := ⟨π,pres _ hp⟩
  exact ⟨ρ * π,G.mul_mem hρ hp,eq.trans (f.iso D x (y ∘ ρ)).symm⟩

theorem laws {w : I → ℝ} {D : X → X → ℝ} (d : Phase.DistLaws D)
    (pos : ∀ i, 0 ≤ w i) (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) :
    Phase.DistLaws (dist G w D) := by
  have m := weighted_laws d pos
  have back (a b : I → X) : dist G w D b a ≤ dist G w D a b := by
    obtain ⟨π,hπ,eq⟩ := attained G w D a b
    let ρ : Relab w := ⟨π⁻¹,pres _ (G.inv_mem hπ)⟩
    have same : (b ∘ π) ∘ ρ.val = b := by
      funext i
      exact congrArg b (π.apply_inv_self i)
    rw [eq,m.sym,←ρ.iso D (b ∘ π) a,same]
    exact le_perm G _ _ _ _ _ (G.inv_mem hπ)
  refine ⟨fun _ _ => m.nn _ _,fun a => ?_,fun a b => le_antisymm (back b a) (back a b),?_⟩
  · exact le_antisymm ((le G w D a a).trans_eq (m.zero _)) (m.nn _ _)
  · intro a b c
    obtain ⟨π,hπ,ha⟩ := attained G w D a b
    obtain ⟨ρ,hρ,hb⟩ := edge G w D b c pres π hπ
    rw [ha,hb]
    exact (le_perm G w D _ _ _ hρ).trans (m.tri _ _ _)

end FlowGroup
