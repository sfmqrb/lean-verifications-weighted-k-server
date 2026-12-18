import Game
import TwoCompetitive
import BypassLex

/-!
Physical lazy simulation. The virtual prefix algorithm can move freely.
Each physical request is answered by moving one eligible coordinate
to its named point. The unpaid distance to the virtual state is a
nonnegative potential. This also resolves per-label positions after a
permutation lift.
-/
noncomputable section
namespace Online
open scoped Classical

section Shadow
variable {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}
    {O : S} {A : Strategy R S}

/-- A physical policy may choose only moves satisfying 'allowed'. -/
theorem shadow (m : Phase.DistLaws d) (closed : Closed ok) (valid : Valid hit ok O A)
    (allowed : S → R → S → Prop)
    (gate : ∀ x r y, hit r y → ∃ z, hit r z ∧ allowed x r z ∧ d x z + d z y ≤ d x y) :
    ∃ B : Strategy R S, Valid hit ok O B ∧
      (∀ rs r, ok (rs ++ [r]) → allowed (B rs) r (B (rs ++ [r]))) ∧
      (∀ rs, ok rs → cost d B rs + d (B rs) (A rs) ≤ cost d A rs) := by
  let move (x : S) (r : R) (y : S) := if h : hit r y then (gate x r y h).choose else x
  let rev : List R → S := List.rec (motive:=fun _ => S) O
    (fun r rs x => move x r (A (rs.reverse ++ [r])))
  let B : Strategy R S := fun rs => rev rs.reverse
  have transition (rs : List R) (r : R) (h : ok (rs ++ [r])) :
      hit r (B (rs ++ [r])) ∧ allowed (B rs) r (B (rs ++ [r])) ∧
      d (B rs) (B (rs ++ [r])) + d (B (rs ++ [r])) (A (rs ++ [r])) ≤ d (B rs) (A (rs ++ [r])) := by
    have step : B (rs ++ [r]) = move (B rs) r (A (rs ++ [r])) := by
      simp only [B,List.reverse_append,List.reverse_singleton,List.singleton_append]
      change move (rev rs.reverse) r (A (rs.reverse.reverse ++ [r])) = _
      rw [List.reverse_reverse]
    rw [step]; unfold move; rw [dif_pos (valid.2 rs r h)]
    exact (gate (B rs) r (A (rs ++ [r])) (valid.2 rs r h)).choose_spec
  refine ⟨B,⟨rfl,fun rs r h => (transition rs r h).1⟩,
    fun rs r h => (transition rs r h).2.1,?_⟩
  intro rs hrs
  induction rs using List.reverseRecOn with
  | nil => rw [cost_nil,cost_nil,valid.1]; change 0 + d O O ≤ 0; simp [m.zero]
  | append_singleton rs r ih =>
    rw [cost_snoc,cost_snoc]
    have prev := ih (closed.2 _ _ hrs).1
    linarith only [prev,(transition rs r hrs).2.2,m.tri (B rs) (A rs) (A (rs ++ [r]))]

/-- Transfer strict competitiveness and retain the one-step restriction. -/
theorem shadow_bound {C : ℝ} (m : Phase.DistLaws d) (closed : Closed ok)
    (alg : Competitive d hit ok C) (O : S) (allowed : S → R → S → Prop)
    (gate : ∀ x r y, hit r y → ∃ z, hit r z ∧ allowed x r z ∧ d x z + d z y ≤ d x y) :
    ∃ B : Strategy R S, Valid hit ok O B ∧
      (∀ rs r, ok (rs ++ [r]) → allowed (B rs) r (B (rs ++ [r]))) ∧
      ∀ rs, ok rs → ∀ P, Phase.Opt d O (rs.map hit) P → cost d B rs ≤ C * P := by
  obtain ⟨A,valid,pay⟩ := alg O
  obtain ⟨B,legal,step,small⟩ := shadow m closed valid allowed gate
  exact ⟨B,legal,step,fun rs h P p =>
    (le_add_of_nonneg_right (m.nn _ _)).trans ((small rs h).trans (pay rs h P p))⟩

end Shadow

section Tuples
variable {I R : Type} [Fintype I] {X : I → Type}
    {d : (i : I) → X i → X i → ℝ}
def Update (U : R → (i : I) → List (X i)) (x : (i : I) → X i) (r : R) (z : (i : I) → X i) :=
  ∃ i, z i ∈ U r i ∧ ∀ j, j ≠ i → z j = x j

theorem product_shadow (m : ∀ i, Phase.DistLaws (d i))
    (U : R → (i : I) → List (X i)) {ok : List R → Prop} (closed : Closed ok)
    {O : (i : I) → X i} {A : Strategy R ((i : I) → X i)}
    (valid : Valid (fun r => productHit (U r)) ok O A) :
    ∃ B : Strategy R ((i : I) → X i), Valid (fun r => productHit (U r)) ok O B ∧
      (∀ rs r, ok (rs ++ [r]) → Update U (B rs) r (B (rs ++ [r]))) ∧
      (∀ rs, ok rs → cost (productDist d) B rs + productDist d (B rs) (A rs) ≤
        cost (productDist d) A rs) := by
  apply shadow (productMetric m) closed valid
  rintro x r y ⟨i,h⟩
  refine ⟨Function.update x i (y i), ⟨i,by simpa using h⟩,
    ⟨i, by simpa using h,fun _ ne => Function.update_of_ne ne _ _⟩,?_⟩
  unfold productDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases eq : j = i
  · subst j; simp [(m i).zero]
  · rw [Function.update_of_ne eq, (m j).zero, zero_add]

/-- Per-label revealed positions hold even if the original virtual lift
swapped labels. Only the virtual lift can pay the full orbit cost. -/
theorem strict_lazy {Y : Type} {D : Y → Y → ℝ} (m : Phase.DistLaws D)
    {w : I → ℝ} (pos : ∀ i, 0 ≤ w i) {C : ℝ}
    (h : Strict (weighted w D) serves C) (O : I → Y) :
    ∃ A : Strategy Y (I → Y), Valid serves (fun _ => True) O A ∧
      (∀ rs r, ∃ i, A (rs ++ [r]) i = r ∧ ∀ j, j ≠ i → A (rs ++ [r]) j = A rs j) ∧
      (∀ rs i, A rs i = O i ∨ A rs i ∈ rs) ∧
      ∀ rs cs, List.Forall₂ serves rs cs → cost (weighted w D) A rs ≤ C * walk (weighted w D) O cs := by
  obtain ⟨V,hV,pay⟩ := h O
  let U := fun (r : Y) (_ : I) => [r]
  have eq : (fun r => productHit (X:=fun _ : I => Y) (U r)) = serves := by
    funext r x; simp [productHit,U,serves]
  rw [←eq] at hV
  obtain ⟨A,valid,step,small⟩ := product_shadow (X:=fun _ : I => Y)
    (d:=fun i a b => w i * D a b) (fun i => scaled_laws m (pos i)) U all_closed hV
  rw [eq] at valid
  have moves (rs : List Y) (r : Y) :
      ∃ i, A (rs ++ [r]) i = r ∧ ∀ j, j ≠ i → A (rs ++ [r]) j = A rs j := by
    obtain ⟨i,e,still⟩ := step rs r trivial
    exact ⟨i,List.mem_singleton.mp e,still⟩
  refine ⟨A,valid,moves,?_,?_⟩
  · intro rs i
    induction rs using List.reverseRecOn with
    | nil => exact Or.inl (congrFun valid.1 i)
    | append_singleton rs r ih =>
      obtain ⟨j,e,still⟩ := moves rs r
      by_cases hij : i = j
      · subst j; exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr e))
      · rw [still _ hij]; exact ih.imp_right (List.mem_append_left _)
  · intro rs cs hs
    have lo := (weighted_laws m pos).nn (A rs) (V rs)
    exact (le_add_of_nonneg_right lo).trans ((small rs trivial).trans (pay rs cs hs))

end Tuples

section Named
variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
    {rx : R → Option X} {ry : R → Option Y} {ok : List R → Prop}

def Revealed (name : R → Option X) (o : X) (rs : List R) (x : X) :=
  x = o ∨ ∃ r ∈ rs, name r = some x

theorem revealed_step {name : R → Option X} {o x y : X} {rs : List R} {r : R}
    (old : Revealed name o rs x) (h : y = x ∨ name r = some y) :
    Revealed name o (rs ++ [r]) y := by
  rcases h with rfl|h
  · rcases old with e|⟨u,hu,f⟩
    · exact Or.inl e
    · exact Or.inr ⟨u,List.mem_append_left _ hu,f⟩
  · exact Or.inr ⟨r,by simp,h⟩

theorem two_revealed (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (closed : Closed ok)
    (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r, ry r) ≠ (none,none)) (O : X × Y) :
    ∃ A, Valid (Pair.hit rx ry) ok O A ∧
      (∀ rs, ok rs → Revealed rx O.1 rs (A rs).1 ∧ Revealed ry O.2 rs (A rs).2) ∧
      ∀ rs, ok rs → ∀ P, Phase.Opt (Pair.dist dx dy) O (rs.map (Pair.hit rx ry)) P →
        cost (Pair.dist dx dy) A rs ≤ 44800 * P := by
  let move (x : X × Y) (r : R) (y : X × Y) :=
    (y.1 = x.1 ∨ rx r = some y.1) ∧ (y.2 = x.2 ∨ ry r = some y.2)
  have gate : ∀ x r y, Pair.hit rx ry r y → ∃ t, Pair.hit rx ry r t ∧ move x r t ∧
      Pair.dist dx dy x t + Pair.dist dx dy t y ≤ Pair.dist dx dy x y := by
    rintro x r y (h|h)
    · exact ⟨(y.1,x.2),Or.inl h,⟨Or.inr h,Or.inl rfl⟩,by simp [Pair.dist,mx.zero,my.zero]⟩
    · exact ⟨(x.1,y.2),Or.inr h,⟨Or.inl rfl,Or.inr h⟩,by simp [Pair.dist,mx.zero,my.zero,add_comm]⟩
  obtain ⟨A,valid,step,pay⟩ := shadow_bound (Pair.metric mx my) closed
    (two_competitive mx my closed named) O move gate
  refine ⟨A,valid,?_,pay⟩
  intro rs hrs
  induction rs using List.reverseRecOn with
  | nil => rw [valid.1]; exact ⟨Or.inl rfl, Or.inl rfl⟩
  | append_singleton rs r ih =>
    have prev := ih (closed.2 _ _ hrs).1
    exact ⟨revealed_step prev.1 (step rs r hrs).1, revealed_step prev.2 (step rs r hrs).2⟩

theorem By.revealed (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) (O : By.State X Y Z) :
    ∃ A, Valid (By.hit rx ry rb) (By.Legal rx ry rb z) O A ∧
      (∀ rs, By.Legal rx ry rb z rs →
        Revealed rx O.1.1 rs (A rs).1.1 ∧ Revealed ry O.1.2 rs (A rs).1.2 ∧
        Revealed (fun r => some (rb r)) O.2 rs (A rs).2) ∧
      ∀ rs, By.Legal rx ry rb z rs → ∀ P,
        Phase.Opt (By.dist dx dy db) O (rs.map (By.hit rx ry rb)) P →
        cost (By.dist dx dy db) A rs ≤ 17203212800 * P := by
  -- For the metrics in the paper, use the projected Bal strategies and
  -- the lexicographic transformation, including their revealed-point proof.
  by_cases sep : (∀ x y, dx x y = 0 → x = y) ∧ (∀ x y, dy x y = 0 → x = y) ∧
      (∀ x y, db x y = 0 → x = y)
  · obtain ⟨v,p⟩ := By.Lex.competitive mx my mb sep.1 sep.2.1 sep.2.2 rx ry rb z O
    refine ⟨By.Lex.policy mx my mb rx ry rb z O,v,?_,p⟩
    intro rs live
    exact (By.Lex.invariant (O:=O) mx my mb mx my mb live
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
  -- The more general pseudometric statement still admits a lazy simulation.
  let move (x : By.State X Y Z) (r : R) (y : By.State X Y Z) :=
    (y.1.1 = x.1.1 ∨ rx r = some y.1.1) ∧ (y.1.2 = x.1.2 ∨ ry r = some y.1.2) ∧
    (y.2 = x.2 ∨ some (rb r) = some y.2)
  have gate : ∀ x r y, By.hit rx ry rb r y → ∃ t, By.hit rx ry rb r t ∧ move x r t ∧
      By.dist dx dy db x t + By.dist dx dy db t y ≤ By.dist dx dy db x y := by
    rintro x r y ((h|h)|h)
    · exact ⟨((y.1.1,x.1.2),x.2),Or.inl (Or.inl h),⟨Or.inr h,Or.inl rfl,Or.inl rfl⟩,
        by simp only [By.dist,mx.zero,my.zero,mb.zero]; linarith⟩
    · exact ⟨((x.1.1,y.1.2),x.2),Or.inl (Or.inr h),⟨Or.inl rfl,Or.inr h,Or.inl rfl⟩,
        by simp only [By.dist,mx.zero,my.zero,mb.zero]; linarith⟩
    · exact ⟨(x.1,y.2),Or.inr h,⟨Or.inl rfl,Or.inl rfl,Or.inr (congrArg some h)⟩,
        by simp [By.dist,mx.zero,my.zero,mb.zero,add_comm]⟩
  obtain ⟨A,valid,step,pay⟩ := shadow_bound (By.metric mx my mb) By.closed
    (By.competitive mx my mb rx ry rb z) O move gate
  refine ⟨A,valid,?_,pay⟩
  intro rs hrs
  induction rs using List.reverseRecOn with
  | nil => rw [valid.1]; exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  | append_singleton rs r ih =>
    have prev := ih (By.closed.2 _ _ hrs).1
    have h := step rs r hrs
    exact ⟨revealed_step prev.1 h.1, revealed_step prev.2.1 h.2.1, revealed_step prev.2.2 h.2.2⟩

end Named
end Online
