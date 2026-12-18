import FlowSupport
import SharpCount

/-!
Section 3. Use the specified subgroup throughout the transformation,
including when labels of equal weight could admit a larger group.
The orbit space is represented by tuples with the orbit pseudometric.
FlowSupport proves that requests and distance respect representatives
and that, with positive weights in a metric, precisely the members of
one orbit are at distance zero.
-/
noncomputable section
namespace FlowGroup
open Online

variable {I X : Type} [Fintype I] (G : Subgroup (Equiv.Perm I))
  {w : I → ℝ} {D : X → X → ℝ} {w₀ c : ℝ}

theorem project_cost (A : Strategy X (I → X)) (rs : List X) :
    cost (dist G w D) A rs ≤ cost (weighted w D) A rs := by
  induction rs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton rs r ih =>
    rw [cost_snoc,cost_snoc]
    exact add_le_add ih (le G _ _ _ _)

/-- Project a single start-up strategy and apply Lemma 3.1. -/
theorem project_startup (d : Phase.DistLaws D) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i)
    (twoI : 2 ≤ Fintype.card I) (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    (hc : 1 ≤ c) (start : LightStartup w D w₀ c) :
    Startup (dist G w D) serves (fun _ => True) c (amount G) := by
  intro O
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty X := ⟨O (Classical.arbitrary I)⟩
  obtain ⟨A,valid,pay⟩ := start O
  refine ⟨A,valid,?_⟩
  intro rs _ P f opt free v sep
  obtain ⟨F,hF⟩ := fl_exists d (show 1 ≤ Fintype.card I - 1 by omega) rs
  have cheap := lemma31 G d hw₀ low twoI pres free sep hF
  exact (project_cost G A rs).trans ((pay rs P F ((opt_iff G pres).mp opt) hF).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left cheap _) (zero_le_one.trans hc)))

/-- Apply the phase transformation in precisely the chosen orbit metric,
then lift back to the labelled metric with equality of costs. -/
theorem exact_reduction (d : Phase.DistLaws D) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i)
    (twoI : 2 ≤ Fintype.card I) (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    (hc : 1 ≤ c) (start : LightStartup w D w₀ c) :
    Competitive (weighted w D) serves (fun _ => True) (RSS c (amount G)) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have pos := fun i => hw₀.le.trans (low i)
  have projected := project_startup G d hw₀ low twoI pres hc start
  have on_orbits := transform (laws G d pos pres) all_closed
    (SharpCount.subgroup_regular G d pos pres) (two G) hc projected
  intro O
  obtain ⟨A,valid,bound⟩ := on_orbits O
  obtain ⟨B,legal,pay⟩ := lift_strategy G (D:=D) pres all_closed valid
  refine ⟨B,legal,?_⟩
  intro rs h P opt
  rw [(pay rs h).2]
  exact bound rs h P ((opt_iff G pres).mpr opt)

/-- The trivial group fixes all labels. -/
theorem labelled_reduction (d : Phase.DistLaws D) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i)
    (twoI : 2 ≤ Fintype.card I) (hc : 1 ≤ c) (start : LightStartup w D w₀ c) :
    Competitive (weighted w D) serves (fun _ => True)
      (RSS c ((Fintype.card I).factorial + 1)) := by
  have pres : ∀ π ∈ (⊥ : Subgroup (Equiv.Perm I)), ∀ i, w (π i) = w i := by
    intro π hp i
    rw [Subgroup.mem_bot.mp hp]
    rfl
  have one : Nat.card (⊥ : Subgroup (Equiv.Perm I)) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext ?_⟩,⟨1⟩⟩
    exact (Subgroup.mem_bot.mp a.property).trans (Subgroup.mem_bot.mp b.property).symm
  simpa only [amount,one,Nat.div_one] using exact_reduction ⊥ d hw₀ low twoI pres hc start

/-- Relabelling all lights gives one coset for each possible heavy location. -/
theorem heavy_amount (h : I) : amount (SharpCount.fixHeavy h) = Fintype.card I + 1 := by
  classical
  let H := SharpCount.fixHeavy h
  let f : I → Equiv.Perm I ⧸ H := fun i => QuotientGroup.mk (Equiv.swap h i)
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have fix : ((Equiv.swap h i)⁻¹ * Equiv.swap h j) h = h := QuotientGroup.eq.mp eq
      have e := congrArg (Equiv.swap h i) fix
      simpa only [Equiv.Perm.mul_apply,Equiv.Perm.apply_inv_self,Equiv.swap_apply_left] using e.symm
    · intro q
      obtain ⟨π,rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨π h,QuotientGroup.eq.mpr ?_⟩
      change ((Equiv.swap h (π h))⁻¹ * π) h = h
      rw [Equiv.Perm.mul_apply]
      exact (Equiv.swap h (π h)).injective (by simp)
  have same := Nat.card_congr (Equiv.ofBijective f bij)
  rw [count H,Nat.card_eq_fintype_card (α := I)] at same
  exact congrArg (· + 1) same.symm

/-- The heavy server stays distinguished even when it also has unit weight. -/
theorem heavy_reduction (d : Phase.DistLaws D) (h : I) (large : ∀ i, 1 ≤ w i)
    (unit : ∀ i, i ≠ h → w i = 1) (twoI : 2 ≤ Fintype.card I)
    (hc : 1 ≤ c) (start : LightStartup w D 1 c) :
    Competitive (weighted w D) serves (fun _ => True) (RSS c (Fintype.card I + 1)) := by
  rw [← heavy_amount h]
  refine exact_reduction (SharpCount.fixHeavy h) d zero_lt_one large twoI ?_ hc start
  intro π hp i
  change π h = h at hp
  by_cases same : i = h
  · rw [same,hp]
  rw [unit i same,unit _ (fun eq => same (π.injective (eq.trans hp.symm)))]

end FlowGroup
