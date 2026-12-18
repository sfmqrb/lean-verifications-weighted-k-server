import FlowExact

noncomputable section
namespace Online
variable {I X : Type} [Fintype I] {w : I → ℝ} {D : X → X → ℝ}

theorem oneHeavyStep {U : ℝ} (d : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) (many : 2 ≤ Fintype.card I) (u : 1 ≤ U)
    (budget : ∀ (O : I → X) (β : List X → ℝ),
      (∀ rs, freeCost (weighted (fun _ : Fin (Fintype.card I - 1) => 1) D) serves rs (β rs)) →
      let ℓ : ℝ := ↑(Fintype.card I - 1)
      ByBudget (weighted w D) serves (fun _ => True) O β (U * (ℓ*(2*ℓ+1))) U) :
    Competitive (weighted w D) serves (fun _ => True)
      (RSS (8 * (↑(Fintype.card I - 1) : ℝ) * (2*↑(Fintype.card I - 1)+1) * U)
        (Fintype.card I + 1)) := by
  refine FlowGroup.heavy_reduction d h large unit many ?_ (heavyStart d large h many u budget)
  · have a : (1:ℝ) ≤ (↑(Fintype.card I - 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card I - 1 by omega)
    apply one_le_mul_of_one_le_of_one_le _ u
    apply one_le_mul_of_one_le_of_one_le _ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) a

theorem general_step {c w₀ : ℝ} (d : Phase.DistLaws D) (many : 2 ≤ Fintype.card I)
    (hw : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (hc : 1 ≤ c)
    (start : LightStartup w D w₀ c) :
    Competitive (weighted w D) serves (fun _ => True) (RSS c ((Fintype.card I).factorial+1)) := by
  exact FlowGroup.labelled_reduction d hw low many hc start

end Online
