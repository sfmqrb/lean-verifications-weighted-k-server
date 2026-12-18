import WalkerPaper

/-! The two fixed-start routes in the opening example of the introduction. -/
noncomputable section
namespace Paper.Alternating
open PairBridge Online

variable {X : Type}

/-- Alternate between the two points, requesting the second point first. -/
def requests (a b : X) : ℕ → List X
  | 0 => []
  | n + 1 => b :: requests b a n

private theorem parked (a b : X) (p : Pair X) (ha : serves a p) (hb : serves b p)
    (n : ℕ) : List.Forall₂ serves (requests a b n) (List.replicate n p) := by
  induction n generalizing a b with
  | zero => exact .nil
  | succ n ih => exact .cons hb (ih b a hb ha)

variable [MetricSpace X]

private theorem shuttle (a b z : X) (hab : dist a b = 1) (W : ℝ) (n : ℕ) :
    let rs := requests a b n
    let cs := rs.map (fun r => tuple r z)
    rs.length = n ∧ List.Forall₂ serves rs cs ∧
      walk (weighted (tuple 1 W) dist) (tuple a z) cs = n := by
  induction n generalizing a b with
  | zero => exact ⟨rfl, .nil, by simp [requests, walk]⟩
  | succ n ih =>
    obtain ⟨l,s,c⟩ := ih b a ((dist_comm b a).trans hab)
    refine ⟨congrArg Nat.succ l, .cons ⟨false,rfl⟩ s, ?_⟩
    simp [requests, walk, c, weighted, Fintype.sum_bool, tuple, hab, add_comm]

/-- Starting at (a,a), the light server can follow every request for one unit
per step. Moving the heavy server once covers the same word for W in total. -/
theorem two_routes (a b : X) (hab : dist a b = 1) (W : ℝ) (_hW : 1 < W) (n : ℕ) :
    let rs := requests a b (n+1)
    let light := rs.map (fun r => tuple r a)
    let heavy := List.replicate (n+1) (tuple a b)
    let d := weighted (tuple 1 W) (dist : X → X → ℝ)
    rs.length = n+1 ∧ List.Forall₂ serves rs light ∧ walk d (tuple a a) light = (n : ℝ)+1 ∧
      List.Forall₂ serves rs heavy ∧ walk d (tuple a a) heavy = W := by
  have rest : walk (weighted (tuple 1 W) dist) (tuple a b) (List.replicate n (tuple a b)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, walk, ih, weighted, Fintype.sum_bool, tuple]
  obtain ⟨l,s,c⟩ := shuttle a b a hab W (n+1)
  refine ⟨l,s,by simpa using c,parked a b _ ⟨false,rfl⟩ ⟨true,rfl⟩ (n+1),?_⟩
  simp [List.replicate_succ, walk, rest, weighted, Fintype.sum_bool, tuple, hab]

end Paper.Alternating
