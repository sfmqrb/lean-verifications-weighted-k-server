import IntegralFlow

/-!
Lower bounds via an auxiliary source and sink. Forced and optional arcs
are explicit unit copies. We need no separate saturation assumption:
the net cut equality of the flow yields the circulation inequality, and
complementing the cut gives the reverse inequality.
-/
namespace IntegralFlow
namespace Lower

variable {V : Type}
inductive Aug (V : Type) where
  | source
  | sink
  | old (x : V)
open Aug

def recover : Arc (Aug V) → Option (Arc V)
  | (.old x, .old y) => some (x,y)
  | _ => none

def residualArcs (free : List (Arc V)) :=
  free.map (fun e => (old e.1,old e.2))

def extra : List (Arc V) → List (Arc (Aug V))
  | [] => []
  | (x,y)::es => (source,old y)::(old x,sink)::extra es

def augmented (fixed free : List (Arc V)) := residualArcs free ++ extra fixed
def restrict (p : Cut (Aug V)) : Cut V := fun x => p (old x)
def extend (p : Cut V) : Cut (Aug V)
  | .old x => p x
  | .source => true
  | .sink => false

theorem clean_extra (fixed : List (Arc V)) :
    (extra fixed).filterMap recover = [] := by
  induction fixed with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp [extra,recover,ih]

theorem clean (fixed free : List (Arc V)) :
    (augmented fixed free).filterMap recover = free := by
  rw [augmented, List.filterMap_append, clean_extra, List.append_nil]
  induction free with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp only [residualArcs,List.map_cons,List.filterMap_cons,recover] at *
    rw [ih]

theorem cap_add (es fs : List (Arc V)) (p : Cut V) :
    capacity (es ++ fs) p = capacity es p + capacity fs p :=
  List.countP_append

theorem cap_sub {es use rest : List (Arc V)} (h : es.Perm (use ++ rest)) (p : Cut V) :
    capacity es p = capacity use p + capacity rest p :=
  (h.countP_eq _).trans (cap_add _ _ _)

theorem cap_restrict (es : List (Arc (Aug V))) (p : Cut (Aug V)) :
    capacity (es.filterMap recover) (restrict p) ≤ capacity es p := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    cases x <;> cases y <;>
      simp only [capacity, List.filterMap_cons, recover, List.countP_cons, leaves, restrict] at * <;>
      omega

theorem cap_free (es : List (Arc V)) (p : Cut (Aug V)) :
    capacity (residualArcs es) p = capacity es (restrict p) := by
  unfold capacity residualArcs restrict
  rw [List.countP_map]
  rfl

theorem cap_extra (es : List (Arc V)) (p : Cut (Aug V))
    (hs : p source = true) (ht : p sink = false) :
    capacity (extra es) p + capacity es (complement (restrict p)) =
      es.length + capacity es (restrict p) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    unfold capacity at *
    cases hx : p (old x) <;> cases hy : p (old y) <;>
      simp [extra,List.countP_cons,leaves,complement,restrict,hx,hy,hs,ht] at * <;>
      omega

theorem cap_aux (fixed free : List (Arc V)) (p : Cut (Aug V))
    (hs : p source = true) (ht : p sink = false) :
    capacity (augmented fixed free) p + capacity fixed (complement (restrict p)) =
      fixed.length + capacity (fixed ++ free) (restrict p) := by
  rw [augmented,cap_add,cap_free,cap_add]
  have h := cap_extra fixed p hs ht
  omega

/-- The lower-bound circulation theorem for every finite directed multigraph.
The selected optional arcs are a submultiset. After adding all mandatory
arcs, the resulting multigraph is balanced across every cut. -/
theorem circulation (fixed free : List (Arc V))
    (cuts : ∀ p, capacity fixed p ≤ capacity (fixed ++ free) (complement p)) :
    ∃ used unused, free.Perm (used ++ unused) ∧
      ∀ p, capacity (fixed ++ used) p = capacity (fixed ++ used) (complement p) := by
  have cc : ∀ p : Cut (Aug V), p source = true → p sink = false →
      fixed.length ≤ capacity (augmented fixed free) p := by
    intro p hs ht
    have h := cap_aux fixed free p hs ht
    have c := cuts (complement (restrict p))
    have ee : complement (complement (restrict p)) = restrict p := by
      funext x; simp [complement]
    rw [ee] at c
    omega
  obtain ⟨taken,⟨rest,partition⟩,balance⟩ := integral_flow _ _ _ _ cc
  have hp := partition.filterMap recover
  rw [clean,List.filterMap_append] at hp
  have ge : ∀ p, capacity (fixed ++ taken.filterMap recover) (complement p) ≤
      capacity (fixed ++ taken.filterMap recover) p := by
    intro p
    have hh := cap_aux fixed free (extend p) rfl rfl
    have eq := balance (extend p)
    have sum1 := cap_sub partition (extend p)
    have sum2 := cap_sub hp p
    have small1 := cap_restrict taken (complement (extend p))
    have small2 := cap_restrict rest (extend p)
    have h1 : restrict (extend p) = p := rfl
    have h2 : restrict (complement (extend p)) = complement p := rfl
    have h3 : one (extend p) source = 1 := rfl
    have h4 : one (extend p) sink = 0 := rfl
    rw [h1,cap_add] at hh
    rw [h2] at small1
    rw [h1] at small2
    rw [h3,h4,Nat.mul_zero,Nat.mul_one] at eq
    rw [cap_add,cap_add]
    omega
  refine ⟨_,_,hp,fun p => Nat.le_antisymm ?_ (ge p)⟩
  have rev := ge (complement p)
  have eq : complement (complement p) = p := by funext x; simp [complement]
  rwa [eq] at rev

end Lower
end IntegralFlow
