import Servers
import Journey
import Product
import Bypass
import Mathlib.Data.NNReal.Basic

/-!
The two-coordinate system of Theorem 5.2. Arbitrary (possibly infinite and
different) spaces, real-valued costs, one or both slots named at every
admissible request. Derives the start-up bound for the actual Balance strategy
from Opt, FreeWork and strict endpoint independence.
-/
noncomputable section
open scoped NNReal
namespace Online.Pair

variable {X Y R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ}
  {rx : R → Option X} {ry : R → Option Y} {ok : List R → Prop}

def dist (dx : X → X → ℝ) (dy : Y → Y → ℝ) (x y : X × Y) :=
  dx x.1 y.1 + dy x.2 y.2

def hit (rx : R → Option X) (ry : R → Option Y) (r : R) (z : X × Y) :=
  rx r = some z.1 ∨ ry r = some z.2

theorem metric (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) :
    Phase.DistLaws (dist dx dy) where
  nn _ _ := add_nonneg (mx.nn _ _) (my.nn _ _)
  zero _ := by simp [dist,mx.zero,my.zero]
  sym _ _ := by unfold dist; rw [mx.sym,my.sym]
  tri a b c := by
    unfold dist
    linarith only [mx.tri a.1 b.1 c.1, my.tri a.2 b.2 c.2]

theorem regular (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r, ry r) ≠ (none,none)) :
    Regular (dist dx dy) (hit rx ry) ok := by
  apply regular_of_gated (metric mx my)
  intro rs h r hr x
  let choices := (rx r).toList.map (fun a => (a,x.2)) ++ (ry r).toList.map (fun b => (x.1,b))
  refine ⟨choices, ?_, ?_, ?_⟩
  · have valid := named rs h r hr
    cases hx : rx r <;> cases hy : ry r <;> simp [choices,hx,hy] at valid ⊢
  · intro y hy
    rcases List.mem_append.mp hy with hx|hy
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact Or.inl (by simpa using ha)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact Or.inr (by simpa using hb)
  · rintro y (hx|hy)
    · refine ⟨(y.1,x.2), List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y.1,?_,rfl⟩)), ?_⟩
      · simp [hx]
      · simp [dist,mx.zero,my.zero]
    · refine ⟨(x.1,y.2), List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y.2,?_,rfl⟩)), ?_⟩
      · simp [hy]
      · simp [dist,mx.zero,my.zero,add_comm]

instance nonnegativeCosts : Bypass.Cost ℝ≥0 where
  refl := le_refl
  trans := le_trans
  nonneg := fun _ => zero_le _
  zeroAdd := zero_add
  comm := add_comm
  assoc := add_assoc
  plus := add_le_add

def liftD (m : Phase.DistLaws dx) : Bypass.Dist X ℝ≥0 where
  d x y := ⟨dx x y, m.nn x y⟩
  tri x y z := NNReal.coe_le_coe.mp (m.tri x y z)

theorem lift_zero (m : Phase.DistLaws dx) (x : X) : (liftD m).d x x = 0 :=
  NNReal.eq (m.zero x)

theorem lift_symm (m : Phase.DistLaws dx) (x y : X) : (liftD m).d x y = (liftD m).d y x :=
  NNReal.eq (m.sym x y)

theorem walk_pair (u : X × Y) (ps : List (X × Y)) :
    walk (dist dx dy) u ps =
      walk dx u.1 (ps.map Prod.fst) + walk dy u.2 (ps.map Prod.snd) := by
  induction ps generalizing u with
  | nil => simp [walk]
  | cons x xs ih => simp only [List.map_cons, walk, ih, dist]; ring

theorem walk_drop_end (m : Phase.DistLaws dx) (x : X) (ps : List X) (z : X) :
    walk dx x ps ≤ walk dx x (ps ++ [z]) := by
  induction ps generalizing x with
  | nil => simp [walk,m.nn]
  | cons y ys ih => exact add_le_add_left (ih y) _

theorem walk_to_end (m : Phase.DistLaws dx) (x : X) (ps : List X) (z : X) :
    dx x z ≤ walk dx x (ps ++ [z]) := by
  induction ps generalizing x with
  | nil => simp [walk]
  | cons y ys ih => exact (m.tri x y z).trans (add_le_add_left (ih y) _)

theorem walk_visit_end (m : Phase.DistLaws dx) (x : X) (ps : List X) (z : X)
    (y : X) (hy : y ∈ ps ++ [z]) : dx y z ≤ walk dx x (ps ++ [z]) := by
  induction ps generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp hy; simp [walk,m.zero,m.nn]
  | cons a ps ih =>
    rw [List.cons_append,walk]
    apply le_trans _ (le_add_of_nonneg_left (m.nn x a))
    rcases List.mem_cons.mp hy with h|h
    · subst y; exact walk_to_end m _ _ _
    · exact ih a h

theorem itinerary_coe (m : Phase.DistLaws dx) (x : X) (ps : List X) :
    (↑(Bypass.len (liftD m) id (x :: ps)) : ℝ) = walk dx x ps := by
  induction ps generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [Bypass.len,NNReal.coe_add,ih,walk]
    rfl

theorem length_le (m : Phase.DistLaws dx) (x z : X) (p : ℕ → X) (n : ℕ) :
    (↑(Bypass.len (liftD m) p (List.range n)) : ℝ) ≤
      walk dx x (((List.range n).map p) ++ [z]) := by
  rw [← Bypass.travelMap]
  apply le_trans _ (walk_drop_end m _ _ _)
  rw [← itinerary_coe m]
  exact NNReal.coe_le_coe.mpr (Bypass.dropHead _ _ _ _)

section Traces

/-- A frame at each request, extended by the final endpoint after the word.
The extension makes the separation statement apply at all natural indices. -/
structure Frames (dx : X → X → ℝ) (dy : Y → Y → ℝ)
    (rx : R → Option X) (ry : R → Option Y) (rs : List R) (O z : X × Y) (t : ℝ) where
  p : ℕ → X × Y
  serves : ∀ i (h : i < rs.length), hit rx ry rs[i] (p i)
  terminal : ∀ i, rs.length ≤ i → p i = z
  price : walk dx O.1 (((List.range rs.length).map (fun i => (p i).1)) ++ [z.1]) +
          walk dy O.2 (((List.range rs.length).map (fun i => (p i).2)) ++ [z.2]) ≤ t

variable {rs : List R} {O z : X × Y} {t : ℝ}

theorem frames (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (h : Phase.Path (dist dx dy) O (rs.map (hit rx ry)) z t) :
    Nonempty (Frames dx dy rx ry rs O z t) := by
  obtain ⟨p,served,price⟩ := path_states (metric mx my) h
  let q := fun i => if i < rs.length then p i else z
  have eq : (List.range rs.length).map q = (List.range rs.length).map p := by
    apply List.map_congr_left
    intro i hi
    exact if_pos (List.mem_range.mp hi)
  refine ⟨⟨q,fun i hi => by simpa only [q,if_pos hi] using served i hi,
    fun i hi => if_neg (not_lt.mpr hi),?_⟩⟩
  rw [← eq, walk_pair] at price
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def] at price
  exact price

abbrev Slots (X Y : Type) : Bool → Type
  | false => X
  | true => Y

def slotsD (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) :
    (b : Bool) → Bypass.Dist (Slots X Y b) ℝ≥0
  | false => liftD mx
  | true => liftD my

def names (rx : R → Option X) (ry : R → Option Y) (rs : List R) :
    (b : Bool) → ℕ → Option (Slots X Y b)
  | false => fun i => if h : i < rs.length then rx rs[i] else none
  | true => fun i => if h : i < rs.length then ry rs[i] else none

def coords (p : ℕ → X × Y) : (i : Bool) → ℕ → Slots X Y i
  | false => fun t => (p t).1
  | true => fun t => (p t).2

theorem names_map (rx : R → Option X) (ry : R → Option Y) (rs : List R) :
    (List.range rs.length).map (fun t =>
      (names rx ry rs false t, names rx ry rs true t)) =
      rs.map (fun r => (rx r, ry r)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have h : i < rs.length := by simpa using hi
  simp [names, h]

theorem Frames.covers (a : Frames dx dy rx ry rs O z t) (i : ℕ) (hi : i ∈ List.range rs.length) :
    names rx ry rs false i = some (a.p i).1 ∨ names rx ry rs true i = some (a.p i).2 := by
  have h := List.mem_range.mp hi
  simpa [names,h,hit] using a.serves i h

theorem Frames.labels (a : Frames dx dy rx ry rs O z t) :
    ∃ label, Bypass.Serves (names rx ry rs) (coords a.p)
      (fun i => i ∈ List.range rs.length) label := by
  classical
  refine ⟨fun i => if names rx ry rs false i = some (a.p i).1 then false else true,?_⟩
  intro i hi
  dsimp only
  by_cases h : names rx ry rs false i = some (a.p i).1
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact (a.covers i hi).resolve_left h

theorem Frames.contains {T : Type} (a : Frames dx dy rx ry rs O z t) (f : X × Y → T) (i : ℕ) :
    f (a.p i) ∈ ((List.range rs.length).map (fun j => f (a.p j))) ++ [f z] := by
  by_cases h : i < rs.length
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (by rw [a.terminal i (le_of_not_gt h)]; simp))

theorem Frames.separated {O' z' : X × Y} {t' : ℝ}
    (a : Frames dx dy rx ry rs O z t) (b : Frames dx dy rx ry rs O' z' t')
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (far : ¬ dist dx dy z z' ≤ t + t') :
    Bypass.Separated (coords a.p) (coords b.p) := by
  by_contra fail
  have meets : ∀ i, ∃ k, coords a.p i k = coords b.p i k := by
    intro i
    by_contra! h
    exact fail ⟨i,h⟩
  obtain ⟨i,hi⟩ := meets false
  obtain ⟨j,hj⟩ := meets true
  change (a.p i).1 = (b.p i).1 at hi
  change (a.p j).2 = (b.p j).2 at hj
  have ax := walk_visit_end mx O.1 _ _ _ (a.contains Prod.fst i)
  have bx := walk_visit_end mx O'.1 _ _ _ (b.contains Prod.fst i)
  have ay := walk_visit_end my O.2 _ _ _ (a.contains Prod.snd j)
  have by' := walk_visit_end my O'.2 _ _ _ (b.contains Prod.snd j)
  have hx := mx.tri z.1 (a.p i).1 z'.1
  have hy := my.tri z.2 (a.p j).2 z'.2
  rw [mx.sym z.1 (a.p i).1, hi] at hx
  rw [my.sym z.2 (a.p j).2, hj] at hy
  rw [hi] at ax
  rw [hj] at ay
  apply far
  unfold dist
  linarith only [ax,bx,ay,by',hx,hy,a.price,b.price]

theorem Frames.offline (a : Frames dx dy rx ry rs O z t)
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) :
    (↑(Bypass.itinerary (liftD mx) O.1 (List.range rs.length) (fun i => (a.p i).1) +
        Bypass.itinerary (liftD my) O.2 (List.range rs.length) (fun i => (a.p i).2)) : ℝ) ≤ t := by
  rw [NNReal.coe_add, Bypass.itinerary, Bypass.itinerary, itinerary_coe, itinerary_coe]
  exact (add_le_add (walk_drop_end mx _ _ _) (walk_drop_end my _ _ _)).trans a.price

theorem Frames.legs (a : Frames dx dy rx ry rs O z t)
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) :
    (↑(Bypass.len (liftD mx) (fun i => (a.p i).1) (List.range rs.length)) : ℝ) +
    (↑(Bypass.len (liftD my) (fun i => (a.p i).2) (List.range rs.length)) : ℝ) ≤ t :=
  (add_le_add (length_le mx _ _ _ _) (length_le my _ _ _ _)).trans a.price

end Traces

section Balance

variable (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
  (rx : R → Option X) (ry : R → Option Y) [DecidableEq X] [DecidableEq Y]

def run (O : X × Y) (rs : List R) : Bypass.State X Y ℝ≥0 :=
  Bypass.balance (liftD mx) (liftD my) O.1 O.2 (rs.map (fun r => (rx r,ry r)))

def play (O : X × Y) : Strategy R (X × Y) :=
  fun rs => ((run mx my rx ry O rs).x,(run mx my rx ry O rs).y)

theorem snoc (O : X × Y) (rs : List R) (r : R) (hr : (rx r,ry r) ≠ (none,none)) :
    hit rx ry r (play mx my rx ry O (rs ++ [r])) ∧
    (↑(Bypass.score (run mx my rx ry O (rs ++ [r]))) : ℝ) =
    (↑(Bypass.score (run mx my rx ry O rs)) : ℝ) +
      dist dx dy (play mx my rx ry O rs) (play mx my rx ry O (rs ++ [r])) := by
  have step := Bypass.stepCorrect (liftD mx) (liftD my) (lift_zero mx) (lift_zero my)
    (run mx my rx ry O rs) (rx r,ry r) hr
  have eq : run mx my rx ry O (rs ++ [r]) =
      Bypass.step (liftD mx) (liftD my) (run mx my rx ry O rs) (rx r,ry r) := by
    simp [run,Bypass.balance]
  unfold play
  rw [eq]
  obtain ⟨hit,first,second⟩ := step
  refine ⟨hit,?_⟩
  rw [Bypass.score,Bypass.score,first,second]
  simp only [NNReal.coe_add,dist,liftD,NNReal.coe_mk]
  ring

theorem price (O : X × Y) (rs : List R)
    (hr : ∀ r ∈ rs, (rx r,ry r) ≠ (none,none)) :
    cost (dist dx dy) (play mx my rx ry O) rs =
    (↑(Bypass.score (run mx my rx ry O rs)) : ℝ) := by
  induction rs using List.reverseRecOn with
  | nil => simp [run,Bypass.balance,Bypass.score]
  | append_singleton u r ih =>
    rw [cost_snoc, (snoc mx my rx ry O u r (hr r (by simp))).2,
      ih (fun t ht => hr t (List.mem_append_left _ ht))]

end Balance

theorem startup (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r, ry r) ≠ (none,none)) :
    Startup (dist dx dy) (hit rx ry) ok 4 3 := by
  classical
  intro O
  refine ⟨play mx my rx ry O,⟨rfl,fun u r hu =>
    (snoc mx my rx ry O u r (named _ hu r (by simp))).1⟩,?_⟩
  intro rs h P w opt free v independent
  obtain ⟨z,path⟩ := opt.1
  have pos := ((metric mx my).nn _ _).trans (path.direct (metric mx my))
  obtain ⟨p⟩ := frames mx my path
  obtain ⟨oa,pa⟩ := (free (v 0)).1
  obtain ⟨ob,pb⟩ := (free (v 1)).1
  obtain ⟨oc,pc⟩ := (free (v 2)).1
  obtain ⟨a⟩ := frames mx my pa
  obtain ⟨b⟩ := frames mx my pb
  obtain ⟨c⟩ := frames mx my pc
  obtain ⟨A,ha⟩ := a.labels
  obtain ⟨B,hb⟩ := b.labels
  obtain ⟨C,hc⟩ := c.labels
  have symm : ∀ (i : Bool) x y, (slotsD mx my i).d x y = (slotsD mx my i).d y x := by
    intro i; cases i
    · exact lift_symm mx
    · exact lift_symm my
  have zero : ∀ (i : Bool) x, (slotsD mx my i).d x x = 0 := by
    intro i; cases i
    · exact lift_zero mx
    · exact lift_zero my
  have bound := Bypass.oneSidedStartup (P:=Slots X Y) le_total (slotsD mx my) symm zero
    (List.range rs.length) (names rx ry rs) O.1 O.2 (fun i => (p.p i).1) (fun i => (p.p i).2)
    ⟨P,pos⟩ (NNReal.coe_le_coe.mp (p.offline mx my)) p.covers
    (coords a.p) (coords b.p) (coords c.p) A B C ha hb hc
    (a.separated b mx my (independent 0 1 (by decide) (by decide) (by decide)))
    (a.separated c mx my (independent 0 2 (by decide) (by decide) (by decide)))
    (b.separated c mx my (independent 1 2 (by decide) (by decide) (by decide)))
  have realBound := NNReal.coe_le_coe.mpr bound
  rw [names_map] at realBound
  simp only [NNReal.coe_add,NNReal.coe_mk,slotsD,coords] at realBound
  rw [price mx my rx ry O rs (named _ h)]
  simp only [Phase.sum, zero_add, run]
  linarith only [realBound,a.legs mx my,b.legs mx my,c.legs mx my,pos]

end Online.Pair
