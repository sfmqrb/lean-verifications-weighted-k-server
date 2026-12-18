import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
noncomputable section
namespace Online
variable {I X : Type} [Fintype I]
def weighted (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) : ℝ :=
  ∑ i, w i * D (x i) (y i)
def serves (r : X) (x : I → X) : Prop := ∃ i, x i = r

theorem weighted_laws {w : I → ℝ} {D : X → X → ℝ} (d : Phase.DistLaws D)
    (pos : ∀ i, 0 ≤ w i) : Phase.DistLaws (weighted w D) where
  nn _ _ := Finset.sum_nonneg (fun i _ => mul_nonneg (pos i) (d.nn _ _))
  zero _ := by simp [weighted, d.zero]
  sym x y := Finset.sum_congr rfl (fun _ _ => by rw [d.sym])
  tri x y z := by
    unfold weighted
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (d.tri _ _ _) (pos i))

def freeCost {S R : Type} (d : S → S → ℝ) (hit : R → S → Prop) (rs : List R) (p : ℝ) : Prop :=
  (∃ x y, Phase.Path d x (rs.map hit) y p) ∧
  ∀ x y v, Phase.Path d x (rs.map hit) y v → p ≤ v

def Startup {S R : Type} (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop)
    (c : ℝ) (m : ℕ) : Prop :=
  ∀ O : S, ∃ A : Strategy R S, Valid hit ok O A ∧
    ∀ rs, ok rs → ∀ P w, Phase.Opt d O (rs.map hit) P → Phase.FreeWork d (rs.map hit) w →
      ∀ v, Phase.Independent d w v m → cost d A rs ≤ c * (P + Phase.sum (fun i => w (v i)) m)

end Online
