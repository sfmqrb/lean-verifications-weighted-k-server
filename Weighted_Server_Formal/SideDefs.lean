import PairBridge

noncomputable section
namespace PairBridge
open ServerCover

def price (w v u : ℝ) : Label → ℝ
  | .L => w
  | .H2 => v
  | .H3 => u

def hit2S {X : Type} (eligible : X → Label → Prop) (a b : Label) (r : X) (x : Pair X) :=
  (x false = r ∧ eligible r a) ∨ (x true = r ∧ eligible r b)

variable {X : Type} (D : Transfer.Dist X ℝ) (w v u : ℝ) (eligible : X → Label → Prop)

def pairDist (a b : Label) := two D (price w v u a) (price w v u b)

/-- Attainment by some eligible pair and an optimality inequality against
every legal path for every fixed pair of different labels. -/
def sideCost (rs : List X) (B : ℝ) : Prop :=
  (∃ a b : Label, a ≠ b ∧
    Online.freeCost (pairDist D w v u a b) (hit2S eligible a b) rs B) ∧
  ∀ (a b : Label), a ≠ b → ∀ x y P,
    Phase.Path (pairDist D w v u a b) x (rs.map (hit2S eligible a b)) y P → B ≤ P

theorem price_min (wv : w ≤ v) (vu : v ≤ u) (a : Label) : w ≤ price w v u a := by
  cases a with
  | L => exact le_rfl
  | H2 => exact wv
  | H3 => exact wv.trans vu

theorem pair_laws (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u) (a b : Label) :
    Phase.DistLaws (pairDist D w v u a b) :=
  two_laws _ _ _ (hw.trans (price_min w v u wv vu a)) (hw.trans (price_min w v u wv vu b))

end PairBridge
