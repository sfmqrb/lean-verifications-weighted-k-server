import AnchorReal
import Envelope

namespace PairBridge
theorem anchor_bound {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ) (hv : 1 ≤ v) (hu : v ≤ u) :
    AnchorBound D v u := by
  intro E O B light positive
  exact Anchor.candidate D v u E O B hv hu light positive
end PairBridge
