import Transfer

/-! At time t each pair of walkers gives two entries of the same frame. -/
namespace WalkerTransfer
open WeightedSplice
variable {X I : Type}

def walkers (x : Nat → X) (l h : I → Nat → X) (t : Nat) : Frame I X :=
  ⟨x t, fun i => l i t, fun i => h i t⟩

end WalkerTransfer
