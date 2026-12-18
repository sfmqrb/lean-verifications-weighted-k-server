import Product
import Journey

/-!
Lemma 2.1 on arbitrary finite dependent products. We show a stronger
version allowing each meeting to occur at different times on the two
trajectories. The final theorem chooses optimal trajectories from
attained free work functions and applies the separation estimate.
-/
noncomputable section
namespace Online
variable {S : Type} {δ : S → S → ℝ}

private theorem from_visit (metric : Phase.DistLaws δ)
    {x u : S} {ss : List S} (e : S) (h : u ∈ x :: ss) :
    δ u e ≤ walk δ x (ss ++ [e]) := by
  induction ss generalizing x u with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    simp [walk]
  | cons a ss ih =>
    rw [List.cons_append, walk]
    rcases List.mem_cons.mp h with rfl|hu
    · exact (metric.tri _ a _).trans
        (add_le_add_left (ih (List.mem_cons_self ..)) _)
    · exact (ih hu).trans (le_add_of_nonneg_left (metric.nn _ _))

variable {I : Type} [Fintype I] {X : I → Type}
  {d : (i : I) → X i → X i → ℝ}
  {x y e f : (i : I) → X i} {ss ts : List ((i : I) → X i)}

theorem product_walk (d : (i : I) → X i → X i → ℝ)
    (x : (i : I) → X i) (ss : List ((i : I) → X i)) :
    walk (productDist d) x ss =
    ∑ i, walk (d i) (x i) (ss.map (fun a => a i)) := by
  induction ss generalizing x with
  | nil => simp [walk]
  | cons y ss ih =>
    simp only [walk, List.map_cons, Finset.sum_add_distrib,ih,productDist]

/-- Different coordinates may meet at unrelated times. Even under
this relaxation, strict separation forces one coordinate never to meet. -/
theorem product_separation (m : ∀ i, Phase.DistLaws (d i))
    (sep : walk (productDist d) x (ss ++ [e]) + walk (productDist d) y (ts ++ [f]) <
      productDist d e f) :
    ∃ i : I, ∀ a ∈ x :: ss, ∀ b ∈ y :: ts, a i ≠ b i := by
  classical
  by_contra fail
  apply not_le.mpr sep
  rw [product_walk,product_walk,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have meets : ∃ a ∈ x :: ss, ∃ b ∈ y :: ts, a i = b i := by
    by_contra none
    exact fail ⟨i,fun a ha b hb same => none ⟨a,ha,b,hb,same⟩⟩
  obtain ⟨a,ha,b,hb,same⟩ := meets
  have left : a i ∈ x i :: ss.map (fun z => z i) :=
    List.mem_map_of_mem (f:=fun z => z i) ha
  have right : b i ∈ y i :: ts.map (fun z => z i) :=
    List.mem_map_of_mem (f:=fun z => z i) hb
  simp only [List.map_append,List.map_cons,List.map_nil]
  refine ((m i).tri (e i) (a i) (f i)).trans (add_le_add ?_ ?_)
  · rw [(m i).sym]
    exact from_visit (m i) _ left
  · rw [same]
    exact from_visit (m i) _ right

private theorem trajectory_path {R : Type} {hit : R → S → Prop} {rs : List R} {cs : List S}
    (δ : S → S → ℝ) (h : List.Forall₂ hit rs cs) (x z : S) :
    Phase.Path δ x (rs.map hit) z (walk δ x (cs ++ [z])) := by
  induction h generalizing x with
  | nil => exact .move (.idle z)
  | @cons r y _ _ hr _ ih => exact .move (.hit hr (ih y))

/-- A concrete path with one listed state per request and one final
move to its prescribed endpoint, of cost equal to its free work. -/
private theorem trajectory {R : Type} {hit : R → S → Prop} {rs : List R}
    {w : S → ℝ} (m : Phase.DistLaws δ) (h : Phase.FreeWork δ (rs.map hit) w) (z : S) :
    ∃ x ss, List.Forall₂ hit rs ss ∧ walk δ x (ss ++ [z]) = w z := by
  obtain ⟨x,p⟩ := (h z).1
  obtain ⟨f,hf,price⟩ := path_states m p
  have servesAll : List.Forall₂ hit rs ((List.range rs.length).map f) := by
    refine List.forall₂_iff_get.mpr ⟨by simp,?_⟩
    intro i hi _
    simpa only [List.get_eq_getElem,List.getElem_map,List.getElem_range] using hf i hi
  exact ⟨x,_,servesAll,le_antisymm price ((h z).2 _ _ (trajectory_path δ servesAll x z))⟩

/-- Lemma 2.1, with the serving trajectories extracted directly from
the two optimal paths. No constraints on the coordinate sets are needed. -/
theorem product_independent {R : Type} {hit : R → ((i : I) → X i) → Prop} {rs : List R}
    {w : ((i : I) → X i) → ℝ} (m : ∀ i, Phase.DistLaws (d i))
    (free : Phase.FreeWork (productDist d) (rs.map hit) w)
    (sep : w e + w f < productDist d e f) :
    ∃ x ss y ts, List.Forall₂ hit rs ss ∧ List.Forall₂ hit rs ts ∧
      walk (productDist d) x (ss ++ [e]) = w e ∧
      walk (productDist d) y (ts ++ [f]) = w f ∧
      ∃ i : I, ∀ a ∈ x :: ss, ∀ b ∈ y :: ts, a i ≠ b i := by
  obtain ⟨x,s,ok,left⟩ := trajectory (productMetric m) free e
  obtain ⟨y,t,ok',right⟩ := trajectory (productMetric m) free f
  exact ⟨x,s,y,t,ok,ok',left,right,product_separation m ((add_le_add left.le right.le).trans_lt sep)⟩

private theorem repeat_end (m : Phase.DistLaws δ) (x : S) (ss : List S) (e : S) :
    walk δ x ((ss ++ [e]) ++ [e]) = walk δ x (ss ++ [e]) := by
  induction ss generalizing x with
  | nil => simp [walk,m.zero]
  | cons a ss ih =>
    simp only [List.cons_append,walk,ih]

/-- Endpoint-inclusive separation for arbitrary trajectories. Meetings
at the free starts, the service states and the final paid endpoints are
all ruled out in one common coordinate, even across different times. -/
theorem product_separation_full (m : ∀ i, Phase.DistLaws (d i))
    (sep : walk (productDist d) x (ss ++ [e]) + walk (productDist d) y (ts ++ [f]) <
      productDist d e f) :
    ∃ i : I, ∀ a ∈ x :: (ss ++ [e]), ∀ b ∈ y :: (ts ++ [f]), a i ≠ b i := by
  apply product_separation (e:=e) (f:=f) m
  rw [repeat_end (productMetric m), repeat_end (productMetric m)]
  exact sep

/-- Lemma 2.1 with exact free-work costs and both terminal states included. -/
theorem product_independent_full {R : Type} {hit : R → ((i : I) → X i) → Prop} {rs : List R}
    {w : ((i : I) → X i) → ℝ} (m : ∀ i, Phase.DistLaws (d i))
    (free : Phase.FreeWork (productDist d) (rs.map hit) w)
    (sep : w e + w f < productDist d e f) :
    ∃ x ss y ts, List.Forall₂ hit rs ss ∧ List.Forall₂ hit rs ts ∧
      walk (productDist d) x (ss ++ [e]) = w e ∧
      walk (productDist d) y (ts ++ [f]) = w f ∧
      ∃ i : I, ∀ a ∈ x :: (ss ++ [e]), ∀ b ∈ y :: (ts ++ [f]), a i ≠ b i := by
  obtain ⟨x,s,ok,left⟩ := trajectory (productMetric m) free e
  obtain ⟨y,t,ok',right⟩ := trajectory (productMetric m) free f
  exact ⟨x,s,y,t,ok,ok',left,right,
    product_separation_full m ((add_le_add left.le right.le).trans_lt sep)⟩

end Online
