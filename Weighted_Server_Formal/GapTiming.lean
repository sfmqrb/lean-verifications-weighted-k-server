import Star

/-!
The offline comparison in Proposition 6.2. The slots are copied exactly.
Delaying a leaf visit until the first request that needs it has the same
cost as using it throughout the gap. The suffix may include a reset or
be empty. Nothing is changed in the online algorithm.
-/
namespace Online.Star
variable {X : Type}

/-- Given the slots at each service time, set the bit to q. -/
def withBit (q : Option ℕ) (xs : List (X × X)) : List (Config X) :=
  xs.map (fun x => (x,q))

/-- The paper can use the leaf on the whole prefix before the first
necessary visit, whatever the copied slots were doing. -/
theorem early_service (g : ℕ) (rs : List (Request X)) (xs : List (X × X))
    (n : rs.length = xs.length) (gap : ∀ r ∈ rs, bit r = some g) :
    List.Forall₂ serve rs (withBit (some g) xs) := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp_all [withBit]
  | cons r rs ih =>
    cases xs with
    | nil => simp at n
    | cons x xs =>
      exact .cons (.inr (gap r (by simp)))
        (ih xs (Nat.succ.inj n) (fun a h => gap a (by simp [h])))

/-- At the first necessary visit the two routes coalesce, so the
equality holds with an arbitrary common continuation. -/
theorem gap_timing (dx dy : X → X → ℝ) (b : ℕ → Price) (g : ℕ)
    (start : X × X) (xs : List (X × X)) (first : X × X) (tail : List (Config X)) :
    walk (By.dist dx dy (distance b)) (start,none)
        (withBit none xs ++ (first,some g) :: tail) =
      walk (By.dist dx dy (distance b)) (start,none)
        (withBit (some g) xs ++ (first,some g) :: tail) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [withBit,List.map_cons,List.cons_append,walk] at ih ⊢
    rw [ih x]
    cases xs <;> simp [walk,By.dist,distance,radius] <;> ring

end Online.Star
