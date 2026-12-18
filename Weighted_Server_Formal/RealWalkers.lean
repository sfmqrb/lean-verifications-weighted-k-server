import WeightedRoutes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring

/-!
Theorem 4.1 with real distances, expressed as an assignment of each
request to a light or heavy visit. Distances and prices are converted
exactly to nonnegative reals for the direct proof in WeightedRoutes.
-/

noncomputable section
namespace RealSplice
open NNReal Transfer

variable {X I : Type} (D : Transfer.Dist X ℝ)

theorem distance_nonnegative (x y : X) : 0 ≤ D.d x y := by
  have h := D.tri x y x
  rw [D.zero, D.sym y x] at h
  linarith

def nn : Transfer.Dist X ℝ≥0 where
  d x y := ⟨D.d x y,distance_nonnegative D x y⟩
  zero x := NNReal.coe_injective (D.zero x)
  sym x y := NNReal.coe_injective (D.sym x y)
  tri x y z := D.tri x y z

theorem coe_amount (w : ℝ≥0) (f : Nat → X) (ts : List Nat) :
    NNReal.toReal (amount (nn D) w f ts) = amount D (w:ℝ) f ts := by
  induction ts with
  | nil => rfl
  | cons i t ih =>
    cases t with
    | nil => rfl
    | cons j t =>
      rw [amount,amount,NNReal.coe_add,NNReal.coe_mul,ih]
      rfl

theorem coe_sum (ids : List I) (f : I → ℝ≥0) :
    NNReal.toReal (sumR ids f) = sumR ids (fun i => (f i : ℝ)) := by
  induction ids with
  | nil => rfl
  | cons i t ih =>
    simp only [sumR,List.foldr_cons,NNReal.coe_add] at ih ⊢
    rw [ih]

theorem coe_route (n : Nat) (w v : ℝ≥0) (r : Nat → X) (c : Nat → Bool) :
    NNReal.toReal (route (nn D) n w v r c) = route D n w v r c := by
  rw [route,route,NNReal.coe_add,coe_amount,coe_amount]

/-- Weighted splicing, for any real pseudometric, arbitrary nonnegative
ordered prices, and an arbitrary population of trajectories. The lists in
the route are the complete lists of visits, in order, with free starts. -/
theorem weightedSplicing (ids : List I) (x : Nat → X) (l h : I → Nat → X)
    (n : Nat) (w v : ℝ) (g : Nat) (hw : 0 ≤ w) (wv : w ≤ v)
    (many : 8*g < ids.length)
    (ok : ∀ t ∈ List.range n, WeightedSplice.good ids g (WalkerTransfer.walkers x l h t)) :
    ∃ c, route D n w v x c ≤ 14 * sumR ids (fun i =>
      amount D w (l i) (List.range n) + amount D v (h i) (List.range n)) := by
  obtain ⟨c,paid⟩ := WeightedReal.routes (nn D) ids x l h n
    ⟨w,hw⟩ ⟨v,hw.trans wv⟩ g wv many ok
  have le := NNReal.coe_le_coe.mpr paid
  rw [coe_route,NNReal.coe_mul,NNReal.coe_ofNat,coe_sum] at le
  refine ⟨c,?_⟩
  simpa only [NNReal.coe_add,coe_amount,NNReal.coe_mk,Nat.cast_ofNat] using le

end RealSplice
