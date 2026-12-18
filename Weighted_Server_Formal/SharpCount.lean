import FlowGroup
import Reduction

/-!
# Sharpness of the circulation count

Request one distinct point per label, in any fixed order. Each permutation
gives a stationary zero-cost optimum. The proof uses actual free work
functions and the strict inequality between endpoints. The space and
weights are arbitrary, and the space may be infinite.
-/
noncomputable section
namespace SharpCount
open Online

variable {I X : Type} [Fintype I] {D : X → X → ℝ} {w : I → ℝ}
    {d : (I → X) → (I → X) → ℝ} {p : I → X}

/-- The precise obstruction. The k-1 light optimum is positive even though
the sum of the strict independent free work values vanishes. -/
def Failure (D : X → X → ℝ) (p : I → X) (d : (I → X) → (I → X) → ℝ) (n : ℕ) : Prop :=
  let rs := (Finset.univ : Finset I).toList.map p
  ∃ (P : ℝ) (f : (I → X) → ℝ) (x : ℕ → I → X),
    FL D (Fintype.card I - 1) rs P ∧ 0 < P ∧
    Phase.FreeWork d (rs.map serves) f ∧ Phase.Independent d f x n ∧
    (∀ j < n, f (x j) = 0) ∧ Phase.sum (fun j => f (x j)) n = 0

theorem collapse (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (pos : ∀ i, 0 < w i) {x y : I → X} (zero : weighted w D x y ≤ 0) : x = y := by
  funext i
  apply apart
  have one := Finset.single_le_sum (f := fun j => w j * D (x j) (y j))
    (fun j _ => mul_nonneg (pos j).le (m.nn (x j) (y j))) (Finset.mem_univ i)
  exact le_antisymm (nonpos_of_mul_nonpos_right (one.trans zero) (pos i)) (m.nn _ _)

theorem light_positive (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I) :
    ∃ P, FL D (Fintype.card I - 1) ((Finset.univ : Finset I).toList.map p) P ∧ 0 < P := by
  classical
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty X := ⟨p (Classical.arbitrary I)⟩
  obtain ⟨P,h⟩ := fl_exists m (show 1 ≤ Fintype.card I - 1 by omega)
    ((Finset.univ : Finset I).toList.map p)
  refine ⟨P,h,lt_of_not_ge ?_⟩
  intro zero
  obtain ⟨x,y,path⟩ := h.1
  have metric := weighted_laws m (fun _ : Fin (Fintype.card I - 1) => zero_le_one)
  have covered (i : I) : ∃ j, x j = p i := by
    obtain ⟨z,⟨j,hit⟩,cap⟩ := OnlineDoubling.witness metric path (r := serves (p i))
      (List.mem_map.mpr ⟨p i,List.mem_map.mpr ⟨i,by simp,rfl⟩,rfl⟩)
    have e := collapse m apart (fun _ => zero_lt_one) (cap.trans zero)
    exact ⟨j,by rw [e]; exact hit⟩
  choose f hf using covered
  have mono : Function.Injective f := by
    intro i j eq
    apply inj
    rw [← hf i, ← hf j,eq]
  have impossible := Fintype.card_le_of_injective f mono
  rw [Fintype.card_fin] at impossible
  omega

omit [Fintype I] in
theorem stationary (d : (I → X) → (I → X) → ℝ) (p : I → X)
    (σ : Equiv.Perm I) (is : List I) :
    Phase.Path d (p ∘ σ) ((is.map p).map serves) (p ∘ σ) 0 := by
  induction is with
  | nil => exact .idle _
  | cons i is ih => exact .hit ⟨σ.symm i,by simp⟩ ih

theorem obstruction {T : Type} [Fintype T] [Nonempty T]
    (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I)
    (metric : Phase.DistLaws d) (reg : Regular d serves (fun _ => True))
    (reps : T → Equiv.Perm I)
    (far : ∀ i j, i ≠ j → 0 < d (p ∘ reps i) (p ∘ reps j)) :
    Failure D p d (Fintype.card T) := by
  classical
  let rs := (Finset.univ : Finset I).toList.map p
  let toT (i : ℕ) : T :=
    if h : i < Fintype.card T then (Fintype.equivFin T).symm ⟨i,h⟩ else Classical.arbitrary T
  let x := fun i => p ∘ reps (toT i)
  obtain ⟨P,hP,pos⟩ := light_positive m apart inj two
  obtain ⟨f,hf⟩ := (reg p rs trivial).2.1
  have free (i : ℕ) : f (x i) = 0 := by
    obtain ⟨⟨a,path⟩,best⟩ := hf (x i)
    exact le_antisymm (best _ _ (stationary d p (reps (toT i)) _))
      ((metric.nn a _).trans (path.direct metric))
  refine ⟨P,f,x,hP,pos,hf,?_,fun j _ => free j,?_⟩
  · intro i j hi hj ne
    have diff : toT i ≠ toT j := by
      simp only [toT,dif_pos hi,dif_pos hj]
      exact fun eq => ne (congrArg Fin.val ((Fintype.equivFin T).symm.injective eq))
    rw [free i,free j,zero_add]
    exact not_le.mpr (far _ _ diff)
  · have all (n : ℕ) : Phase.sum (fun j => f (x j)) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Phase.sum,ih,free,add_zero]
    exact all _

/-- For fully labelled configurations k! strict independent endpoints are possible. -/
theorem labelled (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I) (pos : ∀ i, 0 < w i) :
    Failure D p (weighted w D) (Fintype.card I).factorial := by
  classical
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [← Fintype.card_perm]
  refine obstruction m apart inj two (weighted_laws m (fun i => (pos i).le))
    (weighted_regular m (fun i => (pos i).le)) id ?_
  intro i j ne
  apply lt_of_not_ge
  intro h
  exact ne (Equiv.Perm.ext (fun a => inj (congrFun (collapse m apart pos h) a)))

/-- When the heavy weight is unique, each of the k heavy locations survives
the full weight-preserving orbit identification. -/
theorem heavy (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I) (pos : ∀ i, 0 < w i)
    (h : I) (unique : ∀ j, w j = w h → j = h) :
    Failure D p (orbit w D) (Fintype.card I) := by
  classical
  letI : Nonempty I := ⟨h⟩
  refine obstruction m apart inj two (orbit_laws m (fun i => (pos i).le))
    (orbit_regular m (fun i => (pos i).le) _) (fun i => Equiv.swap h i) ?_
  intro i j ne
  apply lt_of_not_ge
  intro low
  obtain ⟨π,eq⟩ := orbit_attained w D (p ∘ Equiv.swap h i) (p ∘ Equiv.swap h j)
  rw [eq] at low
  have e := congrFun (collapse m apart pos low) h
  simp only [Function.comp_apply,unique _ (π.property h),Equiv.swap_apply_left] at e
  exact ne (inj e)

/-- The same finite gates give regularity for any weight-preserving subgroup. -/
theorem subgroup_regular [Nonempty I] (G : Subgroup (Equiv.Perm I))
    (m : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) :
    Regular (FlowGroup.dist G w D) serves (fun _ => True) := by
  apply regular_of_gated (FlowGroup.laws G m pos pres)
  intro _ _ r _ x
  obtain ⟨l,ne,valid,g⟩ := weighted_gate m pos r x
  refine ⟨l,ne,valid,?_⟩
  rintro z ⟨i,hi⟩
  obtain ⟨π,hπ,eq⟩ := FlowGroup.attained G w D x z
  have hit : serves r (z ∘ π) := ⟨π.symm i,by simp [hi]⟩
  obtain ⟨y,hy,h⟩ := g _ hit
  exact ⟨y,hy,(add_le_add (FlowGroup.le G _ _ _ _)
    (FlowGroup.le_perm G _ _ _ _ _ hπ)).trans (h.trans_eq eq.symm)⟩

/-- The general k! / |Γ| lower example. A coset representative is chosen
once and held stationary for every request. -/
theorem subgroup (G : Subgroup (Equiv.Perm I))
    (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I) (pos : ∀ i, 0 < w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) :
    Failure D p (FlowGroup.dist G w D) ((Fintype.card I).factorial / Nat.card G) := by
  classical
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  letI : Fintype (Equiv.Perm I ⧸ G) := Fintype.ofFinite _
  let rep : (Equiv.Perm I ⧸ G) → Equiv.Perm I := fun c => c.out
  have back (c : Equiv.Perm I ⧸ G) : (↑(rep c) : Equiv.Perm I ⧸ G) = c := Quotient.out_eq _
  rw [← FlowGroup.count G,Nat.card_eq_fintype_card]
  refine obstruction m apart inj two (FlowGroup.laws G m (fun i => (pos i).le) pres)
    (subgroup_regular G m (fun i => (pos i).le) pres) rep ?_
  intro a b ne
  apply lt_of_not_ge
  intro zero
  obtain ⟨π,hπ,eq⟩ := FlowGroup.attained G w D (p ∘ rep a) (p ∘ rep b)
  rw [eq] at zero
  have equal := collapse m apart pos zero
  have mul : rep a = rep b * π := Equiv.Perm.ext (fun i => inj (congrFun equal i))
  have membership : (rep b)⁻¹ * rep a ∈ G := by rw [mul,inv_mul_cancel_left]; exact hπ
  have clash : (↑(rep b) : Equiv.Perm I ⧸ G) = ↑(rep a) := QuotientGroup.eq.mpr membership
  rw [back,back] at clash
  exact ne clash.symm

/-- Restricting to permutations of the light labels, whether or not the
designated heavy happens to have weight one. -/
def fixHeavy (h : I) : Subgroup (Equiv.Perm I) where
  carrier := {π | π h = h}
  one_mem' := rfl
  mul_mem' := by
    intro π ρ a b
    change π h = h at a
    change ρ h = h at b
    change π (ρ h) = h
    rw [b,a]
  inv_mem' := by
    intro π a
    change π h = h at a
    change π⁻¹ h = h
    exact (congrArg (fun i => π⁻¹ i) a.symm).trans (π.inv_apply_self h)

/-- Sharpness for the exact group used by the paper in its induction step. -/
theorem lights (m : Phase.DistLaws D) (apart : ∀ x y, D x y = 0 → x = y)
    (inj : Function.Injective p) (two : 2 ≤ Fintype.card I) (pos : ∀ i, 0 < w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) :
    Failure D p (FlowGroup.dist (fixHeavy h) w D) (Fintype.card I) := by
  classical
  letI : Nonempty I := ⟨h⟩
  have pres (π : Equiv.Perm I) (hp : π ∈ fixHeavy h) (i : I) : w (π i) = w i := by
    change π h = h at hp
    by_cases same : i = h
    · rw [same,hp]
    · rw [unit i same,unit _ (fun e => same (π.injective (e.trans hp.symm)))]
  refine obstruction m apart inj two (FlowGroup.laws _ m (fun i => (pos i).le) pres)
    (subgroup_regular _ m (fun i => (pos i).le) pres) (fun i => Equiv.swap h i) ?_
  intro i j ne
  apply lt_of_not_ge
  intro low
  obtain ⟨π,hπ,eq⟩ := FlowGroup.attained (fixHeavy h) w D (p ∘ Equiv.swap h i) (p ∘ Equiv.swap h j)
  rw [eq] at low
  have e := congrFun (collapse m apart pos low) h
  change π h = h at hπ
  simp only [Function.comp_apply,hπ,Equiv.swap_apply_left] at e
  exact ne (inj e)

end SharpCount
