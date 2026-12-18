import Cover
import Weighted

/-! Real-valued route costs for the two splicing results.
Time indices are natural numbers. A terminal position is charged in
the independent witnesses, and the output routes have free starts. -/
namespace Transfer
open ServerCover
variable {R X I : Type} [Zero R] [Add R] [Mul R] [LE R]

structure Dist (X R : Type) [Zero R] [Add R] [LE R] where
  d : X → X → R
  zero : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable (D : Dist X R)
def amount (a : R) (f : Nat → X) : List Nat → R
  | [] => 0
  | [_] => 0
  | x :: y :: t => a * D.d (f x) (f y) + amount a f (y::t)

def sumR (l : List I) (f : I → R) := l.foldr (fun i v => f i + v) 0

variable (p : I → Nat → Label → X) (n : Nat) (w v u : R)
def cost (i : I) :=
  amount D w (fun t => p i t .L) (List.range (n+1)) +
  amount D v (fun t => p i t .H2) (List.range (n+1)) +
  amount D u (fun t => p i t .H3) (List.range (n+1))
def terminal (i j : I) :=
  w * D.d (p i n .L) (p j n .L) + v * D.d (p i n .H2) (p j n .H2) +
  u * D.d (p i n .H3) (p j n .H3)

def route (r : Nat → X) (c : Nat → Bool) :=
  amount D w r ((List.range n).filter (fun t => !(c t))) +
  amount D v r ((List.range n).filter c)

end Transfer
