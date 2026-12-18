import MetricModel

/-!
The literal real-valued recurrence of Section 3.1. Its preceding term is
sufficient in every smaller component. PaperRate proves the logarithmic
estimate by summing the bounds on successive ratios.
-/

noncomputable section
namespace Paper.Exact
open Online

/-- U is indexed by the number of light servers. -/
def U : ℕ → ℝ
  | 0 => 1
  | n+1 => RSS (8 * (↑(n+1) : ℝ) * (2*↑(n+1)+1) * U n) (n+1+2)

theorem initial : U 0 = 1 := rfl

theorem recurrence (i : ℕ) (hi : 1 ≤ i) :
    U i = RSS (8 * (i:ℝ) * (2*i+1) * U (i-1)) (i+2) := by
  cases i with
  | zero => omega
  | succ n => rfl

private theorem factor_ge {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ 25 * ((m:ℝ)+1)^2 * (2*((m:ℝ)+1)/((m:ℝ)-1))^(m-1) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have q : 1 ≤ 2*((m:ℝ)+1)/((m:ℝ)-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
    (one_le_pow₀ q)

private theorem step_ge (n : ℕ) (h : 1 ≤ U n) : U n ≤ U (n+1) := by
  rw [U,RSS]
  have a : 1 ≤ (↑(n+1) : ℝ) := by push_cast; linarith
  have b : 1 ≤ 8 * (↑(n+1) : ℝ) * (2*↑(n+1)+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) a)
      (by linarith)
  have c := le_mul_of_one_le_left (zero_le_one.trans h) b
  refine le_trans ?_ (le_mul_of_one_le_left ?_ (factor_ge (m:=n+1+2) (by omega))) <;>
    linarith only [h,c]

theorem ge (n : ℕ) : 1 ≤ U n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (step_ge n ih)

theorem mono : Monotone U :=
  monotone_nat_of_le_succ (fun n => step_ge n (ge n))

variable {I X : Type} [Fintype I] {D : X → X → ℝ} {w : I → ℝ}
theorem one_heavy (metric : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) :
    Competitive (weighted w D) serves (fun _ => True) (U (Fintype.card I - 1)) := by
  have all (n : ℕ) : ∀ (J : Type) [Fintype J] (v : J → ℝ) (g : J), Fintype.card J = n →
        (∀ j, 1 ≤ v j) → (∀ j, j ≠ g → v j = 1) →
        Competitive (weighted v D) serves (fun _ => True) (U (Fintype.card J - 1)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J fj v g count largeJ fixed
      have pos (i : J) := zero_le_one.trans (largeJ i)
      by_cases many : 2 ≤ Fintype.card J
      · have sub : HeavyServer.Smaller J D (U (Fintype.card J - 1 - 1)) := by
          intro K fk u k lt gl ul
          have ltn : Fintype.card K < n := by omega
          exact widen_ratio (weighted_laws metric (fun i => zero_le_one.trans (gl i)))
            (ih _ ltn K u k rfl gl ul) (mono (by omega))
        rw [recurrence _ (by omega),show Fintype.card J - 1 + 2 = Fintype.card J + 1 by omega]
        have getu := ge (Fintype.card J - 1 - 1)
        exact oneHeavyStep metric largeJ g fixed many getu
          (heavy_budget metric largeJ g fixed many (zero_le_one.trans getu) sub)
      · have size : 0 < Fintype.card J := @Fintype.card_pos _ _ ⟨g⟩
        have one : Fintype.card J = 1 := by omega
        rw [one]
        exact one_server metric pos one
  exact all _ I w h rfl large unit

theorem rounded_heavy (metric : Phase.DistLaws D) {p ψ : ℝ} (pos : 0 < p)
    (factor : 1 ≤ ψ) (h : I) (large : ∀ i, p ≤ w i) (light : ∀ i, i ≠ h → w i ≤ ψ * p) :
    Competitive (weighted w D) serves (fun _ => True) (ψ * U (Fintype.card I - 1)) := by
  classical
  letI : Nonempty I := ⟨h⟩
  let d := fun x y => p * D x y
  let v (i : I) := if i = h then w i / p else 1
  have ge (i : I) : 1 ≤ v i := by
    unfold v
    split
    · exact (one_le_div pos).mpr (large _)
    · exact le_rfl
  have m : Phase.DistLaws d := scaled_laws metric pos.le
  have fixed (i : I) (ne : i ≠ h) : v i = 1 := if_neg ne
  have cheap (i : I) : v i * p ≤ w i := by
    by_cases eq : i = h
    · exact le_of_eq (by rw [show v i = w i / p from if_pos eq,div_mul_cancel₀ _ pos.ne'])
    · rw [fixed i eq,one_mul]
      exact large i
  have high (i : I) : w i ≤ ψ * (v i * p) := by
    by_cases eq : i = h
    · rw [show v i = w i / p from if_pos eq,div_mul_cancel₀ _ pos.ne']
      exact le_mul_of_one_le_left (pos.le.trans (large i)) factor
    · rw [fixed i eq,one_mul]
      exact light i eq
  apply compare_metrics _ _ (zero_le_one.trans factor) (zero_le_one.trans (Paper.Exact.ge _))
    (weighted_regular m (fun i => zero_le_one.trans (ge i))) (Paper.Exact.one_heavy m ge h fixed)
  · intro x y
    apply Finset.sum_le_sum
    intro i _
    dsimp only [d]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cheap i) (metric.nn _ _)
  · intro x y
    unfold weighted
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [d]
    rw [← mul_assoc (v i), ← mul_assoc ψ]
    exact mul_le_mul_of_nonneg_right (high i) (metric.nn _ _)

end Paper.Exact
