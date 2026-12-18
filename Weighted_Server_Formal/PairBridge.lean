import RealSplice
import Servers

/-!
Real path semantics for splicing. An assignment of requests to two
coordinates yields a genuine serving path, including on empty inputs or
when one coordinate is unused. The first assigned request in each
coordinate determines its free starting point.
-/

noncomputable section
namespace PairBridge
open ServerCover

abbrev State (X : Type) := Label → X
abbrev Pair (X : Type) := Bool → X

variable {X T : Type} (D : Transfer.Dist X ℝ) (w v u : ℝ)

def three (x y : State X) : ℝ :=
  w * D.d (x .L) (y .L) + v * D.d (x .H2) (y .H2) + u * D.d (x .H3) (y .H3)

def two (x y : Pair X) : ℝ :=
  w * D.d (x false) (y false) + v * D.d (x true) (y true)

def hit3S (eligible : X → Label → Prop) (r : X) (x : State X) :=
  ∃ a, x a = r ∧ eligible r a

theorem three_laws (hw : 0 ≤ w) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    Phase.DistLaws (three D w v u) where
  nn x y := add_nonneg (add_nonneg
    (mul_nonneg hw (RealSplice.distance_nonnegative D _ _))
    (mul_nonneg hv (RealSplice.distance_nonnegative D _ _)))
    (mul_nonneg hu (RealSplice.distance_nonnegative D _ _))
  zero x := by simp [three,D.zero]
  sym x y := by
    unfold three
    rw [D.sym (x .L), D.sym (x .H2), D.sym (x .H3)]
  tri x y z := by
    have a := mul_le_mul_of_nonneg_left (D.tri (x .L) (y .L) (z .L)) hw
    have b := mul_le_mul_of_nonneg_left (D.tri (x .H2) (y .H2) (z .H2)) hv
    have c := mul_le_mul_of_nonneg_left (D.tri (x .H3) (y .H3) (z .H3)) hu
    simp only [mul_add] at a b c
    unfold three
    linarith

theorem two_laws (hw : 0 ≤ w) (hv : 0 ≤ v) :
    Phase.DistLaws (two D w v) where
  nn x y := add_nonneg (mul_nonneg hw (RealSplice.distance_nonnegative D _ _))
    (mul_nonneg hv (RealSplice.distance_nonnegative D _ _))
  zero x := by simp [two,D.zero]
  sym x y := by
    unfold two
    rw [D.sym (x false), D.sym (x true)]
  tri x y z := by
    have a := mul_le_mul_of_nonneg_left (D.tri (x false) (y false) (z false)) hw
    have b := mul_le_mul_of_nonneg_left (D.tri (x true) (y true) (z true)) hv
    simp only [mul_add] at a b
    unfold two
    linarith

def length (d : X → X → ℝ) : List X → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: t => d x y + length d (y::t)

theorem length_map (f : Nat → X) (ts : List Nat) :
    length (fun x y => w * D.d x y) (ts.map f) = Transfer.amount D w f ts := by
  induction ts with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t => exact congrArg (fun c => w * D.d (f x) (f y) + c) ih

theorem head_cost (d : X → X → ℝ) (zero : ∀ a, d a a = 0) (a : X) (s : List X) :
    d a (s.headD a) + length d s = length d (a :: s) := by
  cases s with
  | nil => simp [length,zero]
  | cons => rfl

def tuple (a b : X) : Pair X
  | false => a
  | true => b

def both (left right : X → X → ℝ) (x y : Pair X) : ℝ :=
  left (x false) (y false) + right (x true) (y true)

theorem route_path (left right : X → X → ℝ) (zl : ∀ a, left a a = 0)
    (zr : ∀ a, right a a = 0) (r : T → X) (c : T → Bool) (hit : X → Pair X → Prop)
    (ts : List T) (serves : ∀ i ∈ ts, ∀ s : Pair X, s (c i) = r i → hit (r i) s) (a b : X) :
    let xs := (ts.filter (fun t => !(c t))).map r
    let ys := (ts.filter c).map r
    ∃ e, Phase.Path (both left right) (tuple (xs.headD a) (ys.headD b))
      ((ts.map r).map hit) e (length left xs + length right ys) := by
  induction ts generalizing a b with
  | nil =>
    refine ⟨tuple a b,?_⟩
    change Phase.Path _ (tuple a b) [] (tuple a b) (0+0)
    rw [zero_add]
    exact .idle _
  | cons i ts ih =>
    let xs := (ts.filter (fun t => !(c t))).map r
    let ys := (ts.filter c).map r
    specialize ih (fun j hj => serves j (List.mem_cons_of_mem _ hj))
    cases eq : c i with
    | false =>
      obtain ⟨e,p⟩ := ih (r i) b
      let s := tuple (r i) (ys.headD b)
      have m := Phase.Path.move (x:=s) p
      change Phase.Path _ s _ e
        ((left (r i) (xs.headD (r i)) + right (ys.headD b) (ys.headD b)) +
          (length left xs + length right ys)) at m
      rw [zr, add_zero, ←add_assoc, head_cost left zl] at m
      have h := serves i (List.mem_cons_self) s (by rw [eq]; rfl)
      simp only [List.filter_cons, eq, Bool.not_false, if_true, Bool.false_eq_true,
        if_false, List.map_cons]
      exact ⟨e,.hit h m⟩
    | true =>
      obtain ⟨e,p⟩ := ih a (r i)
      let s := tuple (xs.headD a) (r i)
      have m := Phase.Path.move (x:=s) p
      change Phase.Path _ s _ e
        ((left (xs.headD a) (xs.headD a) + right (r i) (ys.headD (r i))) +
          (length left xs + length right ys)) at m
      rw [zl,zero_add,add_left_comm,head_cost right zr] at m
      have h := serves i (List.mem_cons_self) s (by rw [eq]; rfl)
      simp only [List.filter_cons, eq, Bool.not_true, if_true, Bool.false_eq_true,
        if_false, List.map_cons]
      exact ⟨e,.hit h m⟩

theorem pair_path (n : Nat) (r : Nat → X) (c : Nat → Bool) :
    ∃ O e, Phase.Path (two D w v) O (((List.range n).map r).map Online.serves) e
      (Transfer.route D n w v r c) := by
  obtain ⟨e,p⟩ := route_path (fun x y => w*D.d x y) (fun x y => v*D.d x y)
    (by simp [D.zero]) (by simp [D.zero]) r c Online.serves (List.range n)
    (fun i _ _ h => ⟨c i,h⟩) (r 0) (r 0)
  rw [length_map, length_map] at p
  exact ⟨_,e,p⟩

theorem weightedSplicing (ids : List T) (x : Nat → X) (l h : T → Nat → X)
    (n g : Nat) (hw : 0 ≤ w) (wv : w ≤ v)
    (many : 8*g < ids.length)
    (ok : ∀ t ∈ List.range n, WeightedSplice.good ids g (WalkerTransfer.walkers x l h t)) :
    ∃ O e P, Phase.Path (two D w v) O (((List.range n).map x).map Online.serves) e P ∧
      P ≤ 14 * Transfer.sumR ids (fun i =>
        Transfer.amount D w (l i) (List.range n) + Transfer.amount D v (h i) (List.range n)) := by
  obtain ⟨c,hc⟩ := RealSplice.weightedSplicing D ids x l h n w v g hw wv many ok
  obtain ⟨O,e,p⟩ := pair_path D w v n x c
  exact ⟨O,e,_,p,hc⟩

end PairBridge
