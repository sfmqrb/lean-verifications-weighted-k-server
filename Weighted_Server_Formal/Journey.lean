import Model

noncomputable section
namespace Online
variable {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop} {rs : List R}
    {O z : S} {t : ℝ}

/-- Cost of a chronological list of states, counted from a specified start. -/
def walk (d : S → S → ℝ) (O : S) : List S → ℝ
  | [] => 0
  | x::xs => d O x + walk d x xs

theorem walk_triangle (metric : Phase.DistLaws d) (x y : S) (xs : List S) :
    walk d x xs ≤ d x y + walk d y xs := by
  cases xs with
  | nil => simp [walk, metric.nn]
  | cons z zs => rw [walk,walk,← add_assoc]; exact add_le_add_right (metric.tri x y z) _

theorem walk_nonneg (metric : Phase.DistLaws d) (x : S) (xs : List S) : 0 ≤ walk d x xs := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons y ys ih => exact add_nonneg (metric.nn _ _) (ih y)

private theorem extract (metric : Phase.DistLaws d) {vs : List (S → Prop)}
    (h : Phase.Path d O vs z t) :
    ∀ rs : List R, vs = rs.map hit → ∃ p : Nat → S,
      (∀ i (hi : i < rs.length), hit rs[i] (p i)) ∧
      walk d O (((List.range rs.length).map p) ++ [z]) ≤ t := by
  induction h with
  | idle x =>
    intro l e
    cases l with
    | nil => exact ⟨fun _ => x,by simp, by simp [walk,metric.zero]⟩
    | cons => simp at e
  | @move x y z vs u _ ih =>
    intro l e
    obtain ⟨p,hp,cp⟩ := ih l e
    exact ⟨p,hp,(walk_triangle metric _ y _).trans (add_le_add_left cp _)⟩
  | @hit x z vs r u hx _ ih =>
    intro l e
    cases l with
    | nil => simp at e
    | cons a as =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      obtain ⟨p,hp,cp⟩ := ih as he
      refine ⟨fun i => Nat.casesOn i x p,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact hx
        | succ i => exact hp i (by simpa using hi)
      · simpa [List.range_succ_eq_map,List.map_map,Function.comp_def,walk,metric.zero] using cp

theorem path_states (metric : Phase.DistLaws d) (h : Phase.Path d O (rs.map hit) z t) :
    ∃ p : Nat → S, (∀ i (hi : i < rs.length), hit rs[i] (p i)) ∧
      walk d O (((List.range rs.length).map p) ++ [z]) ≤ t := extract metric h rs rfl

theorem states_path {p : Nat → S} (O z : S) (serves : ∀ i (hi : i < rs.length), hit rs[i] (p i)) :
    Phase.Path d O (rs.map hit) z (walk d O (((List.range rs.length).map p) ++ [z])) := by
  induction rs generalizing O p with
  | nil => exact .move (.idle z)
  | cons r rs ih =>
    have hh := ih (p:=fun i => p (i+1)) (p 0) (fun i hi => serves (i+1) (by simpa))
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,List.cons_append,walk]
    exact .move (.hit (serves 0 (by simp)) hh)

end Online
