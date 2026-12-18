import RealOuter

/-! Theorem 4.1 and Lemma 4.3 use real movement inequalities directly.
The normalized case in the paper has light weight one. -/
namespace RealSplice
open Transfer ServerCover
theorem normalized21 {X I : Type} (D : Transfer.Dist X ℝ) (p : I → Nat → Label → X) (n : Nat) (v u : ℝ)
    (ids : List I) (r : Nat → X) (nd : ids.Nodup) (many : 21 ≤ ids.length)
    (hv : 1 ≤ v) (vu : v ≤ u)
    (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j →
      ¬terminal D p n 1 v u i j ≤ cost D p n 1 v u i + cost D p n 1 v u j)
    (serve : ∀ i ∈ ids, ∀ t ∈ List.range n, ∃ l, p i t l = r t) :
    ∃ c, route D n 1 v r c ≤ 14 * sumR ids (cost D p n 1 v u) :=
  splice21 D p n 1 v u ids r nd many zero_le_one hv vu sep serve
end RealSplice
