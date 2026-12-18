import ExactRate

/-!
Direct proof of the estimates in Theorem 2.2 and §3.1. We bound the
ratios of successive terms of the real recurrence and telescope their
base-two logarithms.
-/
noncomputable section
namespace Paper
open Online

/-- The strict numerical estimate used at the end of Theorem 2.2. -/
theorem exp_constant : 25 * Real.exp 1 ^ 2 < 185 := by
  have h : Real.exp 1 ≤ 68 / 25 := by
    refine (Real.exp_bound' zero_le_one le_rfl (show 0 < 6 by decide)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have sq := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  linarith only [sq]

/-- Bounding the power in the Sitters--Stougie ratio by the exponential. -/
theorem rss_power_exp {m : ℕ} (hm : 2 ≤ m) :
    (((m:ℝ)+1) / ((m:ℝ)-1))^(m-1) ≤ Real.exp 1 ^ 2 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have d : 0 < (m:ℝ) - 1 := by linarith
  have eq : ((m:ℝ)+1) / ((m:ℝ)-1) = 2 / ((m:ℝ)-1) + 1 := by
    field_simp
    ring
  have base := Real.add_one_le_exp (2 / ((m:ℝ)-1))
  rw [←eq] at base
  refine (pow_le_pow_left₀ (by positivity) base (m-1)).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Nat.cast_sub (by omega : 1 ≤ m)]
  norm_num
  exact le_of_eq (by field_simp)

/-- The displayed strict inequality of Theorem 2.2 by its exponential argument. -/
theorem rss_upper_exp {m : ℕ} {c : ℝ} (hm : 2 ≤ m) (hc : 1 ≤ c) :
    RSS c m < 185*((m:ℝ)+1)^2 * 2^(m-1) * (2+5/4*c) := by
  have f := (mul_le_mul_of_nonneg_left (rss_power_exp hm) (by norm_num : (0:ℝ) ≤ 25)).trans_lt
    exp_constant
  have pos : 0 < c := zero_lt_one.trans_le hc
  unfold RSS
  rw [mul_div_assoc,mul_pow]
  convert mul_lt_mul_of_pos_right f
    (show 0 < ((m:ℝ)+1)^2 * 2^(m-1) * (2+5/4*c) by positivity) using 1 <;> ring

theorem rss_upper {m : ℕ} {c : ℝ} (hm : 2 ≤ m) (hc : 1 ≤ c) :
    RSS c m < 185*((m:ℝ)+1)^2 * 2^(m-1) * (2+5/4*c) :=
  rss_upper_exp hm hc

namespace Exact

theorem startup_bound (l : ℕ) (hl : 1 ≤ l) :
    2 + 10 * (l:ℝ) * (2*l+1) * U (l-1) ≤ 32 * (l:ℝ)^2 * U (l-1) := by
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  have u := ge (l-1)
  have a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) h) u
  have b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=1) h) u
  have d := mul_le_mul_of_nonneg_right h (zero_le_one.trans b)
  linarith only [a,d]

private theorem comparison (l : ℕ) :
    185*32*(2:ℝ)^(l+1)*(l:ℝ)^2*((l:ℝ)+3)^2 < (2:ℝ)^(l+14)*((l:ℝ)+2)^4 := by
  have h : (l:ℝ) * ((l:ℝ)+3) ≤ ((l:ℝ)+2)^2 := by linarith
  have q := pow_le_pow_left₀ (by positivity) h 2
  have p := mul_le_mul_of_nonneg_left q (show 0 ≤ 185*32*(2:ℝ)^(l+1) by positivity)
  have t : 0 < (2:ℝ)^(l+1)*((l:ℝ)+2)^4 := by positivity
  rw [show l+14 = l+1+13 by omega,pow_add _ _ 13]
  linarith only [p,t]

/-- Both strict comparisons displayed in the one-heavy proof. -/
theorem adjacent_ratio (l : ℕ) (hl : 1 ≤ l) :
    U l / U (l-1) < 185*32*(2:ℝ)^(l+1)*(l:ℝ)^2*((l:ℝ)+3)^2 ∧
    185*32*(2:ℝ)^(l+1)*(l:ℝ)^2*((l:ℝ)+3)^2 < (2:ℝ)^(l+14)*((l:ℝ)+2)^4 := by
  refine ⟨?_,comparison l⟩
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  have u := ge (l-1)
  have hc : 1 ≤ 8*(l:ℝ)*(2*l+1)*U (l-1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h) (by linarith)) u
  rw [div_lt_iff₀ (zero_lt_one.trans_le u),recurrence l hl]
  apply lt_of_lt_of_le (rss_upper_exp (m:=l+2) (by omega) hc)
  rw [show l+2-1=l+1 by omega,Nat.cast_add,Nat.cast_ofNat]
  convert mul_le_mul_of_nonneg_left (startup_bound l hl)
    (show 0 ≤ 185*((l:ℝ)+3)^2 * 2^(l+1) by positivity) using 1 <;> ring

/-- Logarithmic cost of adding the l-th light server. -/
theorem log_step (l : ℕ) (hl : 1 ≤ l) :
    Real.logb 2 (U l / U (l-1)) < (l:ℝ) + 14 + 4 * Real.logb 2 ((l:ℝ)+2) := by
  obtain ⟨a,b⟩ := adjacent_ratio l hl
  have p (n : ℕ) := zero_lt_one.trans_le (ge n)
  have t := Real.logb_lt_logb (b:=2) (by norm_num) (div_pos (p _) (p _)) (a.trans b)
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at t
  push_cast at t
  simpa only [mul_one] using t

theorem telescope (n : ℕ) :
    Real.logb 2 (U n) = ∑ i ∈ Finset.range n, Real.logb 2 (U (i+1) / U i) := by
  have p (i : ℕ) := (zero_lt_one.trans_le (ge i)).ne'
  have e := Finset.sum_range_sub (fun i => Real.logb 2 (U i)) n
  simp only [Real.logb_div (p _) (p _),e,initial,Real.logb_one,sub_zero]

private theorem sum_terms (n : ℕ) (L : ℝ) :
    (∑ i ∈ Finset.range n, ((↑(i+1) : ℝ) + 14 + 4*L)) =
      (n:ℝ)*(n+1)/2 + 14*n + 4*n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

/-- Summation over all lights, keeping the exact number of summands. -/
theorem log_sum (n : ℕ) :
    Real.logb 2 (U n) ≤ (n:ℝ)*(n+1)/2 + 14*n + 4*n*Real.logb 2 ((n:ℝ)+2) := by
  rw [telescope,←sum_terms]
  apply Finset.sum_le_sum
  intro i hi
  apply (log_step (i+1) (by omega)).le.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have ih : i+1 ≤ n := Finset.mem_range.mp hi
  exact add_le_add (by exact_mod_cast ih) le_rfl

/-- The paper's final estimate for k servers obtained directly from U. -/
theorem log_bound_direct (k : ℕ) (hk : 1 ≤ k) :
    Real.logb 2 (U (k-1)) ≤ (k:ℝ)^2/2 + 4*k*Real.logb 2 (k+1) + 14*k := by
  refine (log_sum (k-1)).trans ?_
  rw [Nat.cast_sub hk,Nat.cast_one,show (k:ℝ)-1+2=k+1 by ring]
  have pos := Real.logb_nonneg (b:=2) (x:=(k:ℝ)+1) (by norm_num) (by linarith)
  linarith only [pos,Nat.cast_nonneg (α:=ℝ) k]

alias log_bound := log_bound_direct

/-- Theorem 1.2 with the real recurrence itself, including the spread guarantee. -/
theorem theorem_1_2 (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ U (k-1) ∧
    Real.logb 2 (U (k-1)) ≤ (k:ℝ)^2/2 + 4*k*Real.logb 2 (k+1) + 14*k ∧
    ∀ (X : Type) [MetricSpace X] (w : Fin k → ℝ) (h : Fin k),
      ((∀ i, 1 ≤ w i) → (∀ i, i ≠ h → w i = 1) →
        Strict (weighted w (dist : X → X → ℝ)) serves (U (k-1))) ∧
      (∀ p ψ : ℝ, 0 < p → 1 ≤ ψ → (∀ i, p ≤ w i) →
        (∀ i, i ≠ h → w i ≤ ψ * p) →
        Strict (weighted w (dist : X → X → ℝ)) serves (ψ * U (k-1))) := by
  refine ⟨ge _,log_bound_direct k hk,?_⟩
  intro X m w h
  haveI : Nonempty (Fin k) := ⟨h⟩
  have nonneg := zero_le_one.trans (ge (k-1))
  constructor
  · intro large light
    have pos := fun i => zero_le_one.trans (large i)
    apply (strict_iff (weighted_laws (metric X) pos) (weighted_regular (metric X) pos) nonneg).mpr
    simpa only [Fintype.card_fin] using Paper.Exact.one_heavy (metric X) large h light
  · intro p ψ hp g large light
    have pos := fun i => hp.le.trans (large i)
    apply (strict_iff (weighted_laws (metric X) pos) (weighted_regular (metric X) pos)
      (mul_nonneg (zero_le_one.trans g) nonneg)).mpr
    simpa only [Fintype.card_fin] using Paper.Exact.rounded_heavy (metric X) hp g h large light

end Exact
end Paper
