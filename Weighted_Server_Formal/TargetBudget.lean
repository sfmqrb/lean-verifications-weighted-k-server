import SideDefs

noncomputable section
namespace PairBridge
open ServerCover
open Online

variable {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ)

def SideBudget (eligible : X → Label → Prop) : Prop :=
  ∀ (O : State X) (B : ℝ), 0 < B → ∃ A : Strategy X (State X),
    Valid (hit3S eligible)
      (fun rs => ∃ P, Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P ∧ P ≤ B) O A ∧
    ∀ rs P β, Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P →
      P ≤ B → sideCost D 1 v u eligible rs β →
      cost (three D 1 v u) A rs ≤ 40*137625702401*(B+β)

def NearBudget : Prop :=
  ∀ (O : State X) (B : ℝ), 0 < B → v*u*D.d (O .H2) (O .H3) ≤ (v+u)*B →
    ∃ A : Strategy X (State X),
      Valid (hit3S (fun _ _ => True))
        (fun rs => ∃ P, Phase.Opt (three D 1 v u) O (rs.map (hit3S (fun _ _ => True))) P ∧ P ≤ B) O A ∧
      ∀ rs P β, Phase.Opt (three D 1 v u) O (rs.map (hit3S (fun _ _ => True))) P →
        P ≤ B → freeCost (two D 1 v) serves rs β →
        cost (three D 1 v u) A rs ≤ 24*137625702401*(B+β)

end PairBridge
