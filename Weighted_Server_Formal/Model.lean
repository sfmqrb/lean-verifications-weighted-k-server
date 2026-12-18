import Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card

noncomputable section
instance phaseRealCost : Phase.Cost ℝ where
  assoc := add_assoc
  comm := add_comm
  zero_add := zero_add
  refl := le_refl
  trans := le_trans
  add_le := add_le_add
  cancel := fun h => le_of_add_le_add_right h

namespace Online
variable {S R : Type}
abbrev Strategy (R S : Type) := List R → S

def Closed (ok : List R → Prop) : Prop :=
  ok [] ∧ ∀ u v : List R, ok (u ++ v) → ok u ∧ ok v

def Valid (hit : R → S → Prop) (ok : List R → Prop) (O : S) (A : Strategy R S) : Prop :=
  A [] = O ∧ ∀ (rs : List R) (r : R), ok (rs ++ [r]) → hit r (A (rs ++ [r]))

def costRev (d : S → S → ℝ) (A : Strategy R S) : List R → ℝ
  | [] => 0
  | r::rs => costRev d A rs + d (A rs.reverse) (A (rs.reverse ++ [r]))

def cost (d : S → S → ℝ) (A : Strategy R S) (rs : List R) : ℝ := costRev d A rs.reverse

@[simp] theorem cost_nil (d : S → S → ℝ) (A : Strategy R S) : cost d A [] = 0 := rfl

theorem cost_snoc (d : S → S → ℝ) (A : Strategy R S) (rs : List R) (r : R) :
    cost d A (rs ++ [r]) = cost d A rs + d (A rs) (A (rs ++ [r])) := by
  simp only [cost, List.reverse_append, List.reverse_singleton, List.singleton_append,
    costRev, List.reverse_reverse]

def Regular (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop) : Prop :=
  ∀ (O : S) (rs : List R), ok rs →
    (∃ p, Phase.Opt d O (rs.map hit) p) ∧
    (∃ w, Phase.FreeWork d (rs.map hit) w) ∧
    (∃ f, Phase.Work d O (rs.map hit) f ∧ ∃ s n, Phase.Supports f d s n ∧
      ∀ i, i < n → ∀ u r, rs = u ++ [r] → hit r (s i))

def Competitive (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop) (C : ℝ) : Prop :=
  ∀ O : S, ∃ A : Strategy R S, Valid hit ok O A ∧
    ∀ rs, ok rs → ∀ D, Phase.Opt d O (rs.map hit) D → cost d A rs ≤ C * D


theorem cost_direct {d : S → S → ℝ} (metric : Phase.DistLaws d)
    (A : Strategy R S) (rs : List R) : d (A []) (A rs) ≤ cost d A rs := by
  induction rs using List.reverseRecOn with
  | nil => simp [metric.zero]
  | append_singleton rs r ih =>
    rw [cost_snoc]
    exact (metric.tri _ (A rs) _).trans (add_le_add_right ih _)

theorem cost_nonneg {d : S → S → ℝ} (metric : Phase.DistLaws d)
    (A : Strategy R S) (rs : List R) : 0 ≤ cost d A rs :=
  (metric.nn _ _).trans (cost_direct metric A rs)

private def realize (d : S → S → ℝ) (O : S) (F : List R → R → S → ℝ → S) :
    List R → S × ℝ
  | [] => (O,0)
  | r::rs =>
    let a := realize d O F rs
    (F rs.reverse r a.1 a.2, a.2 + d a.1 (F rs.reverse r a.1 a.2))

/-- Every invariant with a successor at each admissible request is realized
by one prefix strategy, simultaneously on all admissible inputs. -/
theorem followInvariant {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}
    (closed : Closed ok) (O : S) (I : List R → S → ℝ → Prop) (base : I [] O 0)
    (step : ∀ rs r x t, ok (rs ++ [r]) → I rs x t →
      ∃ y, hit r y ∧ I (rs ++ [r]) y (t + d x y)) :
    ∃ A, Valid hit ok O A ∧ ∀ rs, ok rs → I rs (A rs) (cost d A rs) := by
  classical
  let F (rs : List R) (r : R) (x : S) (t : ℝ) :=
    if h : ok (rs ++ [r]) ∧ I rs x t then (step rs r x t h.1 h.2).choose else O
  let run := realize d O F
  let A (rs : List R) := (run rs.reverse).1
  have total (rs : List R) : cost d A rs = (run rs.reverse).2 := by
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      rw [cost_snoc, ih]
      simp only [A, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rfl
  have next (rs : List R) (r : R) (valid : ok (rs ++ [r])) (prev : I rs (A rs) (cost d A rs)) :
      hit r (A (rs ++ [r])) ∧ I (rs ++ [r]) (A (rs ++ [r])) (cost d A (rs ++ [r])) := by
    have eq : A (rs ++ [r]) = F rs r (A rs) (cost d A rs) := by
      rw [total]
      simp only [A,List.reverse_append,List.reverse_singleton,List.singleton_append]
      simp only [run,realize, List.reverse_reverse]
    rw [cost_snoc,eq]
    unfold F
    rw [dif_pos ⟨valid,prev⟩]
    exact (step rs r _ _ valid prev).choose_spec
  have inv (rs : List R) (valid : ok rs) : I rs (A rs) (cost d A rs) := by
    induction rs using List.reverseRecOn with
    | nil => exact base
    | append_singleton rs r ih => exact (next rs r valid (ih (closed.2 _ _ valid).1)).2
  exact ⟨A,⟨rfl,fun rs r v => (next rs r v (inv rs (closed.2 _ _ v).1)).1⟩,inv⟩

end Online
