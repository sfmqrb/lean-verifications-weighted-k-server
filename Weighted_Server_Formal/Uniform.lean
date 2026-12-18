import PaperRate

/-!
Public formulations over arbitrary Mathlib metric spaces. The strategy is
chosen before the requests. All benchmarks in this file quantify over ordinary
lists of service states. No work-function property is assumed by the reader.
-/
noncomputable section
namespace Paper
open Online

/-- Theorem 1.2, including the multiplicative spread extension. -/
theorem theorem_1_2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℝ, 1 ≤ R ∧
      Real.logb 2 R ≤ (k:ℝ)^2/2 + 4*k*Real.logb 2 (k+1) + 14*k ∧
      ∀ (X : Type) [MetricSpace X] (w : Fin k → ℝ) (h : Fin k),
        ((∀ i, 1 ≤ w i) → (∀ i, i ≠ h → w i = 1) →
          Strict (weighted w (dist : X → X → ℝ)) serves R) ∧
        (∀ p ψ : ℝ, 0 < p → 1 ≤ ψ → (∀ i, p ≤ w i) →
          (∀ i, i ≠ h → w i ≤ ψ * p) →
          Strict (weighted w (dist : X → X → ℝ)) serves (ψ * R)) := by
  exact ⟨_,Exact.theorem_1_2 k hk⟩

/-- A family can restrict the metric and the vector of labelled weights together.
The index i of a cheapest server avoids imposing any ordering on the names. -/
abbrev Family (k : ℕ) := (X : Type) → (X → X → ℝ) → (Fin k → ℝ) → Prop

def Uniform {k : ℕ} (F : Family k) (R : ℝ) : Prop :=
  ∀ (X : Type) [MetricSpace X] (w : Fin k → ℝ), F X dist w →
    (∀ i, 0 < w i) → Strict (weighted w (dist : X → X → ℝ)) serves R

def UniformStartup {k : ℕ} (F : Family k) (c : ℝ) : Prop :=
  ∀ (X : Type) [MetricSpace X] (w : Fin k → ℝ), F X dist w →
    (∀ i, 0 < w i) → ∀ i, (∀ j, w i ≤ w j) →
      LightBound w (dist : X → X → ℝ) (w i) c

theorem theorem_1_3_rate {k : ℕ} (hk : 2 ≤ k) (F : Family k) {c : ℝ}
    (hc : 1 ≤ c) (start : UniformStartup F c) :
    Uniform F (RSS c (k.factorial+1)) := by
  intro X m w member pos
  haveI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have many : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have wn : ∀ i, 0 ≤ w i := fun i => (pos i).le
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have low := fun j => h j (Finset.mem_univ j)
  have price := (light_iff (metric X) many wn (pos i).le (zero_le_one.trans hc)).mp
    (start X w member pos i low)
  have rate := general_step (metric X) many (pos i) low hc price
  rw [Fintype.card_fin] at rate
  have p : 1 ≤ RSS c (k.factorial+1) :=
    rss_lower (by have := Nat.factorial_pos k; omega) hc
  exact (strict_iff (weighted_laws (metric X) wn) (weighted_regular (metric X) wn)
    (zero_le_one.trans p)).mpr rate

/-- Theorem 1.3. Each constant precedes the quantifiers over the family. -/
theorem theorem_1_3 {k : ℕ} (hk : 2 ≤ k) (F : Family k) :
    (∃ R : ℝ, 1 ≤ R ∧ Uniform F R) ↔ (∃ c : ℝ, 1 ≤ c ∧ UniformStartup F c) := by
  constructor
  · rintro ⟨R,hR,alg⟩
    refine ⟨R,hR,?_⟩
    intro X m w member pos i _
    haveI : Nonempty (Fin k) := ⟨i⟩
    have wn : ∀ j, 0 ≤ w j := fun j => (pos j).le
    have many : 2 ≤ Fintype.card (Fin k) := by simpa using hk
    apply (light_iff (metric X) many wn (pos i).le (zero_le_one.trans hR)).mpr
    apply startup_of_competitive (metric X) (pos i) hR
    exact (strict_iff (weighted_laws (metric X) wn) (weighted_regular (metric X) wn)
      (zero_le_one.trans hR)).mp (alg X w member pos)
  · rintro ⟨c,hc,start⟩
    exact ⟨_,rss_lower (by have := Nat.factorial_pos k; omega) hc,theorem_1_3_rate hk F hc start⟩

end Paper
