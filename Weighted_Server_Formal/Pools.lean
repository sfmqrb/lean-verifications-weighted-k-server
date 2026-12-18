import OnlineCombine

/-! Finite instances of Lemma 2.5 for the three and five strategies used in Sections 5–6. -/

namespace Online

def Covers {R S : Type} (d : S → S → ℝ) (A : Strategy R S)
    (alive : List R → Prop) (rs : List R) (t : ℝ) :=
  alive rs ∧ cost d A rs ≤ t

variable {R S : Type} {d : S → S → ℝ} {hit : R → S → Prop} {O : S}
  {A1 A2 A3 A4 A5 : Strategy R S} {live1 live2 live3 live4 live5 : List R → Prop}

theorem combineThree (m : Phase.DistLaws d)
    (v1 : Valid hit live1 O A1) (p1 : ∀ rs r, live1 (rs ++ [r]) → live1 rs)
    (v2 : Valid hit live2 O A2) (p2 : ∀ rs r, live2 (rs ++ [r]) → live2 rs)
    (v3 : Valid hit live3 O A3) (p3 : ∀ rs r, live3 (rs ++ [r]) → live3 rs) :
    ∃ B, Valid hit (fun rs => live1 rs ∨ live2 rs ∨ live3 rs) O B ∧
      ∀ rs t, Covers d A1 live1 rs t ∨ Covers d A2 live2 rs t ∨ Covers d A3 live3 rs t →
        cost d B rs ≤ 24 * t := by
  let A : Fin 3 → Strategy R S := fun i => if i = 0 then A1 else if i = 1 then A2 else A3
  let ok : Fin 3 → List R → Prop := fun i =>
    if i = 0 then live1 else if i = 1 then live2 else live3
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have valid : ∀ i, Valid hit (ok i) O (A i) := by
    intro i
    rcases all i with rfl|rfl|rfl
    · exact v1
    · exact v2
    · exact v3
  have perm : ∀ i u r, ok i (u ++ [r]) → ok i u := by
    intro i
    rcases all i with rfl|rfl|rfl
    · exact p1
    · exact p2
    · exact p3
  obtain ⟨B,hB,c⟩ := combine m (by decide) A ok valid perm
  refine ⟨B,⟨hB.1,?_⟩,?_⟩
  · intro rs r h
    apply hB.2
    rcases h with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · intro rs t h
    have bound (i : Fin 3) (hi : Covers d (A i) (ok i) rs t) :
        cost d B rs ≤ 24 * t := by
      have a := c rs i hi.1
      norm_num at a
      exact a.trans (mul_le_mul_of_nonneg_left hi.2 (by norm_num))
    rcases h with h|h|h
    · exact bound 0 h
    · exact bound 1 h
    · exact bound 2 h

theorem combineFive (m : Phase.DistLaws d)
    (v1 : Valid hit live1 O A1) (p1 : ∀ rs r, live1 (rs ++ [r]) → live1 rs)
    (v2 : Valid hit live2 O A2) (p2 : ∀ rs r, live2 (rs ++ [r]) → live2 rs)
    (v3 : Valid hit live3 O A3) (p3 : ∀ rs r, live3 (rs ++ [r]) → live3 rs)
    (v4 : Valid hit live4 O A4) (p4 : ∀ rs r, live4 (rs ++ [r]) → live4 rs)
    (v5 : Valid hit live5 O A5) (p5 : ∀ rs r, live5 (rs ++ [r]) → live5 rs) :
    ∃ B, Valid hit (fun rs => live1 rs ∨ live2 rs ∨ live3 rs ∨ live4 rs ∨ live5 rs) O B ∧
      ∀ rs t, Covers d A1 live1 rs t ∨ Covers d A2 live2 rs t ∨ Covers d A3 live3 rs t ∨
        Covers d A4 live4 rs t ∨ Covers d A5 live5 rs t → cost d B rs ≤ 40 * t := by
  let A : Fin 5 → Strategy R S := fun i =>
    if i = 0 then A1 else if i = 1 then A2 else if i = 2 then A3 else if i = 3 then A4 else A5
  let ok : Fin 5 → List R → Prop := fun i =>
    if i = 0 then live1 else if i = 1 then live2 else if i = 2 then live3
    else if i = 3 then live4 else live5
  have all : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have valid : ∀ i, Valid hit (ok i) O (A i) := by
    intro i
    rcases all i with rfl|rfl|rfl|rfl|rfl
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5
  have perm : ∀ i u r, ok i (u ++ [r]) → ok i u := by
    intro i
    rcases all i with rfl|rfl|rfl|rfl|rfl
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
  obtain ⟨B,hB,c⟩ := combine m (by decide) A ok valid perm
  refine ⟨B,⟨hB.1,?_⟩,?_⟩
  · intro rs r h
    apply hB.2
    rcases h with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · intro rs t h
    have bound (i : Fin 5) (hi : Covers d (A i) (ok i) rs t) :
        cost d B rs ≤ 40 * t := by
      have a := c rs i hi.1
      norm_num at a
      exact a.trans (mul_le_mul_of_nonneg_left hi.2 (by norm_num))
    rcases h with h|h|h|h|h
    · exact bound 0 h
    · exact bound 1 h
    · exact bound 2 h
    · exact bound 3 h
    · exact bound 4 h

end Online
