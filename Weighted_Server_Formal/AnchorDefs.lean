import SideDefs
noncomputable section
namespace PairBridge.Anchor
open ServerCover
variable {X : Type}
def active (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop) (O : State X)
    (B : ℝ) (r : X) : Prop :=
  (v*D.d (O .H2) r ≤ B ∧ eligible r .H2) ∨ (u*D.d (O .H3) r ≤ B ∧ eligible r .H3)
end PairBridge.Anchor
