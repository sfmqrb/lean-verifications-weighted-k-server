import Uniform
import Budgets
import AnchorFull

/-!
The public theorem for three servers. The single ratio is fixed before the
choice of space, weights, initial positions, strategy and request word.
The other two public theorems are in Uniform.lean.

The predicate Strict quantifies over every legal list of offline service
states. Game.lean proves that this is equivalent to using the offline minimum,
and proves that the online cost equals that of the successive prefix responses.
-/
noncomputable section
namespace Paper
open Online ServerCover

def ratio : ℝ := RSS (8 * 4013165482013305800) 21
def distance (X : Type) [MetricSpace X] : Transfer.Dist X ℝ :=
  ⟨dist,dist_self,dist_comm,dist_triangle⟩

theorem three_general {X : Type} (D : Transfer.Dist X ℝ)
    (w v u : ℝ) (hw : 0 < w) (wv : w ≤ v) (vu : v ≤ u) :
    Online.Strict (PairBridge.three D w v u) Online.serves ratio := by
  apply (Online.strict_iff
    (PairBridge.three_laws D w v u hw.le (hw.le.trans wv) (hw.le.trans (wv.trans vu)))
    (PairBridge.three_regular D w v u hw.le wv vu) PairBridge.final_pos.le).mpr
  exact PairBridge.three_result D w v u hw wv vu
    (fun a b ha hb => PairBridge.side_budget D a b ha hb (PairBridge.anchor_bound D a b ha hb))
    (fun a b ha hb => PairBridge.near_budget D a b ha hb (PairBridge.anchor_bound D a b ha hb))

/-- Theorem 1.1. A single deterministic strategy per start pays at most
R times the cost of every feasible offline service sequence from the same start. -/
theorem theorem_1_1 :
    ∃ R : ℝ, 1 ≤ R ∧ R < 2^102 ∧
    ∀ (X : Type) [MetricSpace X] (w v u : ℝ), 0 < w → w ≤ v → v ≤ u →
    Strict (fun x y : Label → X =>
      w * dist (x .L) (y .L) + v * dist (x .H2) (y .H2) + u * dist (x .H3) (y .H3))
      (fun r x => ∃ i, x i = r) R := by
  refine ⟨ratio,rss_lower (by decide) (by norm_num),PairBridge.final_ratio,?_⟩
  intro X m w v u hw wv vu
  exact three_general (distance X) w v u hw wv vu

/-- Direct statement of the comparison, spelling out the prefix strategy
and all service constraints without using a work-function or OPT predicate. -/
theorem prefix_bound (X : Type) [MetricSpace X] (w v u : ℝ)
    (hw : 0 < w) (wv : w ≤ v) (vu : v ≤ u) (O : Label → X) :
    let d := fun x y : Label → X =>
      w * dist (x .L) (y .L) + v * dist (x .H2) (y .H2) + u * dist (x .H3) (y .H3)
    ∃ A : List X → Label → X, A [] = O ∧
      ∀ rs : List X,
      List.Forall₂ (fun r x => ∃ i, x i = r) rs
        ((List.range rs.length).map (fun t => A (rs.take (t+1)))) ∧
      ∀ cs : List (Label → X), List.Forall₂ (fun r x => ∃ i, x i = r) rs cs →
        walk d O ((List.range rs.length).map (fun t => A (rs.take (t+1)))) ≤
        ratio * walk d O cs := by
  intro d
  obtain ⟨A,valid,pay⟩ := three_general (distance X) w v u hw wv vu O
  refine ⟨A,valid.1,fun rs => ⟨responses_serve valid rs,?_⟩⟩
  intro cs legal
  have e := cost_responses d A rs
  rw [valid.1] at e
  exact e.symm.trans_le (pay rs cs legal)

end Paper
