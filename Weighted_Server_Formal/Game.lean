import Reduction
import Journey

/-!
Paper semantics. A route is a list of configurations, exactly one per
request. It has no extra moves before the first service or after the last.
The comparison is against *every* such route. This file proves the equality
of this benchmark with the path model and checks that the online cost is the
sum through the successive prefix responses of a single function.
-/

noncomputable section
namespace Online
variable {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop}
  {O z : S} {rs : List R} {cs : List S} {t C : ℝ}

/-- Configurations played by a prefix strategy, in chronological order. -/
def responses (A : Strategy R S) (xs : List R) : List S :=
  (List.range xs.length).map (fun i => A (xs.take (i+1)))

theorem responses_snoc (A : Strategy R S) (xs : List R) (r : R) :
    responses A (xs ++ [r]) = responses A xs ++ [A (xs ++ [r])] := by
  unfold responses
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, List.take_append]
  refine congrArg (fun ys => ys ++ [A (xs ++ [r])]) (List.map_congr_left ?_)
  intro i hi
  rw [List.take_append_of_le_length (show i+1 ≤ xs.length from List.mem_range.mp hi)]

theorem responses_last (A : Strategy R S) (xs : List R) :
    (responses A xs).getLastD (A []) = A xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs r _ => rw [responses_snoc,List.getLastD_concat]

theorem responses_serve {A : Strategy R S} (valid : Valid hit (fun _ => True) O A)
    (xs : List R) : List.Forall₂ hit xs (responses A xs) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [responses],?_⟩
  intro i hi _
  simp only [responses,List.get_eq_getElem,List.getElem_map,List.getElem_range,
    List.take_succ_eq_append_getElem hi]
  exact valid.2 _ _ trivial

theorem walk_snoc (d : S → S → ℝ) (x : S) (xs : List S) (y : S) :
    walk d x (xs ++ [y]) = walk d x xs + d (xs.getLastD x) y := by
  induction xs generalizing x with
  | nil => simp [walk]
  | cons z zs ih => rw [List.cons_append,walk,walk,ih,List.getLastD_cons,add_assoc]

theorem cost_responses (d : S → S → ℝ) (A : Strategy R S) (xs : List R) :
    cost d A xs = walk d (A []) (responses A xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs r ih => rw [cost_snoc, ih, responses_snoc, walk_snoc, responses_last]

theorem route_path (d : S → S → ℝ) (x : S) (h : List.Forall₂ hit rs cs) :
    ∃ y, Phase.Path d x (rs.map hit) y (walk d x cs) := by
  induction h generalizing x with
  | nil => exact ⟨x, .idle _⟩
  | @cons a b l l' served _ ih =>
    obtain ⟨y,h⟩ := ih b
    exact ⟨y,.move (.hit served h)⟩

theorem path_route (m : Phase.DistLaws d) (h : Phase.Path d O (rs.map hit) z t) :
    ∃ cs, List.Forall₂ hit rs cs ∧ walk d O cs ≤ t := by
  obtain ⟨p,servesAll,price⟩ := path_states m h
  refine ⟨(List.range rs.length).map p,List.forall₂_iff_get.mpr ⟨by simp,?_⟩,?_⟩
  · intro i h₁ _
    simpa only [List.get_eq_getElem,List.getElem_map,List.getElem_range] using servesAll i h₁
  · rw [walk_snoc] at price
    exact (le_add_of_nonneg_right (m.nn _ _)).trans price

/-- A Phase.Opt is exactly an attained minimum over ordinary serving routes. -/
theorem opt_iff_route (m : Phase.DistLaws d) :
    Phase.Opt d O (rs.map hit) t ↔
      (∃ cs, List.Forall₂ hit rs cs ∧ walk d O cs = t) ∧
      ∀ cs, List.Forall₂ hit rs cs → t ≤ walk d O cs := by
  constructor
  · rintro ⟨⟨z,h⟩,best⟩
    have compare (p : List S) (ok : List.Forall₂ hit rs p) : t ≤ walk d O p := by
      obtain ⟨y,path⟩ := route_path d O ok
      exact best y _ path
    obtain ⟨p,ok,small⟩ := path_route m h
    exact ⟨⟨p,ok,le_antisymm small (compare p ok)⟩,compare⟩
  · rintro ⟨⟨p,ok,rfl⟩,best⟩
    refine ⟨route_path d O ok,?_⟩
    intro y v path
    obtain ⟨q,hq,small⟩ := path_route m path
    exact (best q hq).trans small

/-- A free start means that both the starting configuration and the
entire serving route can be chosen independently for each word. -/
theorem free_iff_route (m : Phase.DistLaws d) :
    freeCost d hit rs t ↔
      (∃ x cs, List.Forall₂ hit rs cs ∧ walk d x cs = t) ∧
      ∀ x cs, List.Forall₂ hit rs cs → t ≤ walk d x cs := by
  constructor
  · rintro ⟨⟨x,z,h⟩,best⟩
    have compare (y : S) (p : List S) (ok : List.Forall₂ hit rs p) : t ≤ walk d y p := by
      obtain ⟨e,path⟩ := route_path d y ok
      exact best y e _ path
    obtain ⟨p,ok,small⟩ := path_route m h
    exact ⟨⟨x,p,ok,le_antisymm small (compare x p ok)⟩,compare⟩
  · rintro ⟨⟨x,p,ok,rfl⟩,best⟩
    refine ⟨⟨x,route_path d x ok⟩,?_⟩
    intro a y v path
    obtain ⟨q,hq,small⟩ := path_route m path
    exact (best a q hq).trans small

/-- Strict competitiveness in the direct list model, with no additive term. -/
def Strict (d : S → S → ℝ) (hit : R → S → Prop) (C : ℝ) : Prop :=
  ∀ O : S, ∃ A : Strategy R S, Valid hit (fun _ => True) O A ∧
    ∀ rs cs, List.Forall₂ hit rs cs → cost d A rs ≤ C * walk d O cs

theorem strict_iff (m : Phase.DistLaws d) (reg : Regular d hit (fun _ => True)) (hc : 0 ≤ C) :
    Strict d hit C ↔ Competitive d hit (fun _ => True) C := by
  constructor
  · intro alg x
    obtain ⟨A,valid,pay⟩ := alg x
    refine ⟨A,valid,?_⟩
    intro xs _ P opt
    obtain ⟨p,hp,eq⟩ := ((opt_iff_route m).mp opt).1
    rw [←eq]
    exact pay xs p hp
  · intro alg x
    obtain ⟨A,valid,pay⟩ := alg x
    refine ⟨A,valid,?_⟩
    intro xs p hp
    obtain ⟨P,opt⟩ := (reg x xs trivial).1
    exact (pay xs trivial P opt).trans
      (mul_le_mul_of_nonneg_left (((opt_iff_route m).mp opt).2 p hp) hc)

variable {I X : Type} [Fintype I] {w : I → ℝ} {D : X → X → ℝ} {w₀ c : ℝ}

/-- The supplementary term uses exactly k−1 unit servers and its own free
start F. Both comparisons are against arbitrary serving routes. -/
def LightBound (w : I → ℝ) (D : X → X → ℝ) (w₀ c : ℝ) : Prop :=
  ∀ O : I → X, ∃ A : Strategy X (I → X), Valid serves (fun _ => True) O A ∧
    ∀ rs cs (F : Fin (Fintype.card I - 1) → X) fs,
      List.Forall₂ serves rs cs → List.Forall₂ serves rs fs →
      cost (weighted w D) A rs ≤ c *
        (walk (weighted w D) O cs + w₀ * walk (weighted (fun _ => 1) D) F fs)

theorem light_iff (m : Phase.DistLaws D) (many : 2 ≤ Fintype.card I)
    (pos : ∀ i, 0 ≤ w i) (low : 0 ≤ w₀) (hc : 0 ≤ c) :
    LightBound w D w₀ c ↔ LightStartup w D w₀ c := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have wm := weighted_laws m pos
  have fm := weighted_laws m (fun _ : Fin (Fintype.card I - 1) => zero_le_one)
  constructor
  · intro alg x
    obtain ⟨A,valid,pay⟩ := alg x
    refine ⟨A,valid,?_⟩
    intro xs P F opt free
    obtain ⟨p,hp,ep⟩ := ((opt_iff_route wm).mp opt).1
    obtain ⟨y,q,hq,eq⟩ := ((free_iff_route fm).mp free).1
    rw [←ep,←eq]
    exact pay xs p y q hp hq
  · intro alg x
    haveI : Nonempty X := ⟨x (Classical.arbitrary I)⟩
    obtain ⟨A,valid,pay⟩ := alg x
    refine ⟨A,valid,?_⟩
    intro xs p y q hp hq
    obtain ⟨P,opt⟩ := (weighted_regular m pos x xs trivial).1
    obtain ⟨F,free⟩ := fl_exists m (show 1 ≤ Fintype.card I - 1 by omega) xs
    apply (pay xs P F opt free).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (((opt_iff_route wm).mp opt).2 p hp)
        (mul_le_mul_of_nonneg_left (((free_iff_route fm).mp free).2 y q hq) low)) hc

end Online
