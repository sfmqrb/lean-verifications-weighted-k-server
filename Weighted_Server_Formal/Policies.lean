import Paper

/-! Alternative public statements. One policy is chosen before all spaces,
weights, starts and words. There are no work functions or auxiliary problem
predicates in its obligations. Sums of moves use the successive prefixes. -/
noncomputable section
namespace Paper
open Online ServerCover

/-- Theorem 1.1 with an explicit single policy for all input parameters. -/
theorem one_policy :
    ∃ (R : ℝ) (A : ∀ X : Type, MetricSpace X → ℝ → ℝ → ℝ →
      (Label → X) → List X → (Label → X)), 1 ≤ R ∧ R < 2^102 ∧
      ∀ (X : Type) (m : MetricSpace X) (w v u : ℝ), 0 < w → w ≤ v → v ≤ u →
      ∀ O : Label → X,
      let B := A X m w v u O
      let d := fun x y : Label → X =>
        w * dist (x .L) (y .L) + v * dist (x .H2) (y .H2) + u * dist (x .H3) (y .H3)
      B [] = O ∧ ∀ rs : List X,
        let play := (List.range rs.length).map (fun i => B (rs.take (i+1)))
        List.Forall₂ (fun r x => ∃ i, x i = r) rs play ∧
        ∀ cs : List (Label → X), List.Forall₂ (fun r x => ∃ i, x i = r) rs cs →
          walk d O play ≤ R * walk d O cs := by
  classical
  obtain ⟨R,ge,lt,h⟩ := theorem_1_1
  let A := fun (X : Type) (m : MetricSpace X) (w v u : ℝ) (O : Label → X) =>
    if h₀ : 0 < w ∧ w ≤ v ∧ v ≤ u then
      (h X w v u h₀.1 h₀.2.1 h₀.2.2 O).choose else fun _ => O
  refine ⟨R,A,ge,lt,?_⟩
  intro X m w v u hw hv hu O
  simp only [A,dif_pos (show 0 < w ∧ w ≤ v ∧ v ≤ u from ⟨hw,hv,hu⟩)]
  obtain ⟨ok,pay⟩ := (h X w v u hw hv hu O).choose_spec
  refine ⟨ok.1,fun rs => ⟨responses_serve ok rs,?_⟩⟩
  intro cs legal
  have e := pay rs cs legal
  rw [cost_responses,ok.1] at e
  exact e

/-- A single global prefix policy with the usual k labels. -/
abbrev Policy (k : ℕ) :=
  ∀ X : Type, MetricSpace X → (Fin k → ℝ) → (Fin k → X) → List X → (Fin k → X)

def StrictPolicy {k : ℕ} (F : Family k) (R : ℝ) (A : Policy k) : Prop :=
  ∀ (X : Type) (m : MetricSpace X) (w : Fin k → ℝ), F X dist w →
    (∀ i, 0 < w i) → ∀ O,
    let B := A X m w O
    B [] = O ∧ ∀ rs, List.Forall₂ serves rs (responses B rs) ∧
      ∀ cs, List.Forall₂ serves rs cs →
        walk (weighted w dist) O (responses B rs) ≤ R * walk (weighted w dist) O cs

def StartupPolicy {k : ℕ} (F : Family k) (c : ℝ) (A : Policy k) : Prop :=
  ∀ (X : Type) (m : MetricSpace X) (w : Fin k → ℝ), F X dist w →
    (∀ i, 0 < w i) → ∀ O,
    let B := A X m w O
    B [] = O ∧ ∀ rs, List.Forall₂ serves rs (responses B rs) ∧
      ∀ cs, List.Forall₂ serves rs cs →
      ∀ (i : Fin k), (∀ j, w i ≤ w j) →
      ∀ (z : Fin (k-1) → X) zs, List.Forall₂ serves rs zs →
        walk (weighted w dist) O (responses B rs) ≤ c *
          (walk (weighted w dist) O cs + w i * walk (weighted (fun _ => 1) dist) z zs)

theorem uniform_policy {k : ℕ} {F : Family k} {R : ℝ} (h : Uniform F R) :
    ∃ A, StrictPolicy F R A := by
  classical
  let A : Policy k := fun X m w O =>
    if u : F X dist w ∧ ∀ i, 0 < w i then
      (h X w u.1 u.2 O).choose else fun _ => O
  refine ⟨A,?_⟩
  intro X m w hF hw O
  simp only [A,dif_pos (show F X dist w ∧ ∀ i, 0 < w i from ⟨hF,hw⟩)]
  obtain ⟨ok,pay⟩ := (h X w hF hw O).choose_spec
  refine ⟨ok.1,fun rs => ⟨responses_serve ok rs,?_⟩⟩
  intro cs legal
  have e := pay rs cs legal
  rw [cost_responses,ok.1] at e
  exact e

theorem policy_rate {k : ℕ} (hk : 2 ≤ k) (F : Family k) {c : ℝ} (hc : 1 ≤ c)
    {A : Policy k} (start : StartupPolicy F c A) :
    ∃ B, StrictPolicy F (RSS c (k.factorial+1)) B := by
  apply uniform_policy
  apply theorem_1_3_rate hk F hc
  intro X m w mem pos i low O
  obtain ⟨init,pay⟩ := start X m w mem pos O
  refine ⟨A X m w O,⟨init,?_⟩,?_⟩
  · intro rs r _
    have p := (pay (rs++[r])).1
    rw [responses_snoc] at p
    have e := (List.forall₂_iff_get.mp p).2 rs.length (by simp) (by simp [responses])
    simp only [List.get_eq_getElem] at e
    rw [List.getElem_append_right (by exact le_rfl),
      List.getElem_append_right (by simp [responses])] at e
    simpa [responses] using e
  · rw [Fintype.card_fin]
    intro rs cs z zs legal extra
    rw [cost_responses,init]
    exact (pay rs).2 cs legal i low z zs extra

theorem policy_equivalence {k : ℕ} (hk : 2 ≤ k) (F : Family k) :
    (∃ R, 1 ≤ R ∧ ∃ A, StrictPolicy F R A) ↔ (∃ c, 1 ≤ c ∧ ∃ A, StartupPolicy F c A) := by
  constructor
  · rintro ⟨R,hR,A,strict⟩
    refine ⟨R,hR,A,?_⟩
    intro X m w mem pos O
    obtain ⟨init,pay⟩ := strict X m w mem pos O
    refine ⟨init,fun rs => ⟨(pay rs).1,?_⟩⟩
    intro cs legal i _ z zs _
    exact ((pay rs).2 cs legal).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (pos i).le (walk_nonneg
        (weighted_laws (metric X) (fun _ => zero_le_one)) z zs))) (zero_le_one.trans hR))
  · rintro ⟨c,hc,A,start⟩
    exact ⟨_,rss_lower (by have := Nat.factorial_pos k; omega) hc,policy_rate hk F hc start⟩

/-- The same R works for all spreads. Even the designated label can vary
between instances, since the family condition only asserts that one exists. -/
theorem one_heavy_policy (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℝ, 1 ≤ R ∧
      Real.logb 2 R ≤ (k:ℝ)^2/2 + 4*k*Real.logb 2 (k+1) + 14*k ∧
      ∀ ψ : ℝ, 1 ≤ ψ → ∃ A : Policy k,
        StrictPolicy (fun _ _ w => ∃ (h : Fin k) (p : ℝ), 0 < p ∧
          (∀ i, p ≤ w i) ∧ (∀ i, i ≠ h → w i ≤ ψ * p)) (ψ * R) A := by
  obtain ⟨R,hr,logb,all⟩ := theorem_1_2 k hk
  refine ⟨R,hr,logb,fun ψ hp => uniform_policy ?_⟩
  rintro X m w ⟨h,p,lp,large,light⟩ _
  exact (all X w h).2 p ψ lp hp large light

end Paper
