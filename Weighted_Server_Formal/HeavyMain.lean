import HeavyBudget
import OneHeavyStep
import Transform
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Cost comparisons for the induction and the spread bound in §3.1.
The induction itself is in ExactRate. -/

noncomputable section
namespace Online

variable {S R : Type} {d e : S → S → ℝ} {hit : R → S → Prop}
    {ok : List R → Prop} {U V ψ : ℝ}

theorem widen_ratio (m : Phase.DistLaws d) (alg : Competitive d hit ok U)
    (h : U ≤ V) : Competitive d hit ok V := by
  intro O
  obtain ⟨A,legal,bound⟩ := alg O
  exact ⟨A,legal,fun t ht P opt => (bound _ ht _ opt).trans
    (mul_le_mul_of_nonneg_right h (OnlineDoubling.optNN m opt))⟩

theorem cheaper_path (cheap : ∀ x y, e x y ≤ d x y)
    {x z : S} {rs : List (S → Prop)} {C : ℝ} (p : Phase.Path d x rs z C) :
    ∃ T, Phase.Path e x rs z T ∧ T ≤ C := by
  induction p with
  | idle => exact ⟨0,.idle _,le_rfl⟩
  | move _ ih =>
    obtain ⟨_,path,price⟩ := ih
    exact ⟨_,.move path,add_le_add (cheap _ _) price⟩
  | hit h _ ih =>
    obtain ⟨_,path,price⟩ := ih
    exact ⟨_,.hit h path,price⟩

theorem bounded_cost (scale : ∀ x y, d x y ≤ ψ * e x y) (A : Strategy R S) (t : List R) :
    cost d A t ≤ ψ * cost e A t := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t r ih =>
    rw [cost_snoc,cost_snoc,mul_add]
    exact add_le_add ih (scale _ _)

/-- Uniform comparison of two metrics on the same online problem. -/
theorem compare_metrics (cheap : ∀ x y, e x y ≤ d x y)
    (scale : ∀ x y, d x y ≤ ψ * e x y) (hp : 0 ≤ ψ) (hu : 0 ≤ U)
    (reg : Regular e hit ok) (alg : Competitive e hit ok U) :
    Competitive d hit ok (ψ * U) := by
  intro O
  obtain ⟨A,valid,bound⟩ := alg O
  refine ⟨A,valid,?_⟩
  intro t ht D opt
  obtain ⟨z,path⟩ := opt.1
  obtain ⟨T,other,low⟩ := cheaper_path cheap path
  obtain ⟨P,minimal⟩ := (reg O t ht).1
  rw [mul_assoc]
  exact (bounded_cost scale A t).trans (mul_le_mul_of_nonneg_left ((bound _ ht _ minimal).trans
    (mul_le_mul_of_nonneg_left ((minimal.2 _ _ other).trans low) hu)) hp)

end Online
