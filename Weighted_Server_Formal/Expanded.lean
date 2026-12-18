import Paper

noncomputable section
namespace Paper

/-- Theorem 1.2 with one designated heavy label. Expand the hit predicate,
the distance, and the online plays as a function of successive prefixes. -/
theorem one_heavy_prefix (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℝ, 1 ≤ R ∧ Real.logb 2 R ≤ (k:ℝ)^2/2 + 4*k*Real.logb 2 (k+1) + 14*k ∧
      ∀ (X : Type) [MetricSpace X] (W : ℝ), 1 ≤ W → ∀ h : Fin k,
      ∀ O : Fin k → X, ∃ A : List X → Fin k → X, A [] = O ∧
        (∀ (t : List X) (x : X), ∃ i, A (t ++ [x]) i = x) ∧
        ∀ (t : List X) (cs : List (Fin k → X)), List.Forall₂ (fun x y => ∃ i, y i = x) t cs →
          let d := fun (x y : Fin k → X) =>
            ∑ i, (if i = h then W else 1) * dist (x i) (y i)
          Online.walk d O ((List.range t.length).map (fun i => A (t.take (i+1)))) ≤
            R * Online.walk d O cs := by
  obtain ⟨R,ge,logBound,all⟩ := Paper.theorem_1_2 k hk
  refine ⟨R,ge,logBound,?_⟩
  intro X m W hw h O
  let w := fun i => if i = h then W else (1:ℝ)
  have large : ∀ i, 1 ≤ w i := by intro i; unfold w; split; exact hw; exact le_rfl
  obtain ⟨A,valid,price⟩ := (all X w h).1 large (fun _ ne => if_neg ne) O
  refine ⟨A,valid.1,fun t x => valid.2 t x trivial,?_⟩
  intro t cs feas
  have bound := price t cs feas
  rw [Online.cost_responses,valid.1] at bound
  exact bound

end Paper
