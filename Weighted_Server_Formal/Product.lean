import Gates
import Model

/-!
Finite support and attainment for general product systems. Each request
lists finitely many points for each coordinate. The coordinate metric
may already include a weight. The spaces themselves need not be finite.
-/

noncomputable section
namespace Online
variable {S R : Type}

theorem regular_of_gated {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}
    (metric : Phase.DistLaws d) (gs : ∀ rs, ok rs → ∀ r ∈ rs, Phase.Gated d (hit r)) :
    Regular d hit ok := by
  intro O rs h
  have g : ∀ r ∈ rs.map hit, Phase.Gated d r := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact gs rs h a ha
  have anti : ∀ x y : ℝ, x ≤ y → y ≤ x → x = y := fun _ _ => le_antisymm
  obtain ⟨f,s,n,m,b,v⟩ := Phase.gated_work metric le_total anti O _ g
  refine ⟨Phase.gated_opt metric le_total O _ g, Phase.gated_free metric le_total _ g,
    f,m,s,n,b,?_⟩
  intro i hi u r hr
  apply v i hi (hit r)
  simp only [hr,List.map_append,List.map_cons,List.map_nil,List.getLast?_concat]

variable {I : Type} [Fintype I] {X : I → Type}

def productDist (d : (i : I) → X i → X i → ℝ) (x y : (i : I) → X i) : ℝ :=
  ∑ i, d i (x i) (y i)

omit [Fintype I] in
def productHit (U : (i : I) → List (X i)) (z : (i : I) → X i) : Prop :=
  ∃ i, z i ∈ U i

theorem productMetric {d : (i : I) → X i → X i → ℝ} (m : ∀ i, Phase.DistLaws (d i)) :
    Phase.DistLaws (productDist d) where
  nn _ _ := Finset.sum_nonneg (fun i _ => (m i).nn _ _)
  zero x := Finset.sum_eq_zero (fun i _ => (m i).zero (x i))
  sym _ _ := Finset.sum_congr rfl (fun i _ => (m i).sym _ _)
  tri x y z := by
    unfold productDist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (m i).tri _ _ _

theorem productGate {d : (i : I) → X i → X i → ℝ} (m : ∀ i, Phase.DistLaws (d i))
    (U : (i : I) → List (X i)) (named : ∃ i y, y ∈ U i) :
    Phase.Gated (productDist d) (productHit U) := by
  classical
  intro x
  let l := (Finset.univ : Finset I).toList.flatMap fun i => (U i).map (Function.update x i)
  have mem (i : I) (y : X i) (hy : y ∈ U i) : Function.update x i y ∈ l :=
    List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · obtain ⟨i,y,hy⟩ := named
    exact List.ne_nil_of_mem (mem _ _ hy)
  · intro z hz
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact ⟨i, by simpa only [Function.update_self] using hy⟩
  · intro z hz
    obtain ⟨i,hi⟩ := hz
    refine ⟨Function.update x i (z i), mem _ _ hi, ?_⟩
    unfold productDist
    rw [← Finset.sum_add_distrib]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      rw [Function.update_self, (m i).zero, add_zero]
    · rw [Function.update_of_ne h, (m j).zero, zero_add]

theorem product_regular {d : (i : I) → X i → X i → ℝ} (m : ∀ i, Phase.DistLaws (d i))
    {ok : List R → Prop} {U : R → (i : I) → List (X i)}
    (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i) :
    Regular (productDist d) (fun r => productHit (U r)) ok :=
  regular_of_gated (productMetric m) fun rs h r hr => productGate m (U r) (named rs h r hr)

end Online
