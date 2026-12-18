import OuterBridge
import SideDefs
import SideExact

/-! The five-state inequality of Lemma 6.4, in the real phase-work model. -/
noncomputable section
namespace PairBridge
open ServerCover
open scoped NNReal

instance sideTravelCost : Travel.Cost ℝ≥0 where
  refl := le_refl
  trans := le_trans
  nonneg _ := zero_le _
  zeroAdd := zero_add
  comm := add_comm
  assoc := add_assoc
  plus := add_le_add

variable {X I : Type} (D : Transfer.Dist X ℝ) (w v u : ℝ)
  (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)

def sideMetric (a : Label) : Travel.Metric X ℝ≥0 where
  d x y := ⟨price w v u a * D.d x y, mul_nonneg
    (hw.trans (price_min w v u wv vu a)) (RealSplice.distance_nonnegative D _ _)⟩
  sym x y := NNReal.eq (congrArg (fun z => price w v u a * z) (D.sym x y))
  tri x y z := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_add]
    simp only [NNReal.coe_mk,←mul_add]
    exact mul_le_mul_of_nonneg_left (D.tri x y z) (hw.trans (price_min w v u wv vu a))

include hw wv vu in
theorem travel_length (a : Label) (l : List X) :
    NNReal.toReal (Travel.len (sideMetric D w v u hw wv vu a) l) =
      length (fun x y => price w v u a * D.d x y) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y ys => rw [Travel.len,length,NNReal.coe_add,ih]; rfl

theorem travel_total (f : I → ℝ≥0) (s : List I) :
    NNReal.toReal (Travel.total s f) = Transfer.sumR s (fun i => (f i : ℝ)) := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    simp only [Travel.total,List.map_cons,List.foldr_cons,Transfer.sumR,NNReal.coe_add] at ih ⊢
    rw [ih]

theorem travel_labels (f : Label → ℝ≥0) :
    NNReal.toReal (Travel.total Travel.labels f) =
      (f .L : ℝ) + (f .H2 : ℝ) + (f .H3 : ℝ) := by
  simp only [Travel.labels,Travel.total,List.map_cons,List.map_nil,List.foldr_cons,
    List.foldr_nil,NNReal.coe_add,NNReal.coe_zero,add_zero,add_assoc]

def sliced {n : Nat} (p : Nat → Nat → State X) (i : Nat) (t : Fin n) := p i t

include hw wv vu in
theorem sliced_price (n : Nat) (p : Nat → Nat → State X)
    (e : Nat → State X) (ends : ∀ i, p i n = e i) (i : Nat) :
    NNReal.toReal (Travel.price (sideMetric D w v u hw wv vu) (sliced p) e (List.finRange n) i) =
      Transfer.cost D p n w v u i := by
  have eq (a : Label) :
      (List.finRange n).map (fun t => sliced p i t a) ++ [e i a] =
      (List.range (n+1)).map (fun t => p i t a) := by
    rw [List.range_succ,List.map_append,List.map_singleton,ends,←List.map_coe_finRange,List.map_map]
    rfl
  simp only [Travel.price,travel_labels,travel_length,eq,length_map,Transfer.cost,price]

include hw wv vu in
theorem sliced_dist (e : Nat → State X) (i j : Nat) :
    NNReal.toReal (Travel.apartCost (sideMetric D w v u hw wv vu) e i j) =
      three D w v u (e i) (e j) := by
  rw [Travel.apartCost,travel_labels]
  rfl

theorem get_range (rs : List X) : (List.finRange rs.length).map rs.get = rs := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp

variable {eligible : X → Label → Prop}

theorem eligibility (light : ∀ x, eligible x .L)
    (unique : ∀ x, ¬(eligible x .H2 ∧ eligible x .H3)) (r : X) :
    ∃ a : Label, ∀ b, eligible r b ↔ b = .L ∨ b = a := by
  by_cases h : eligible r .H2
  · have n : ¬eligible r .H3 := fun e => unique r ⟨h,e⟩
    exact ⟨.H2,by intro b; cases b <;> simp [h,n,light]⟩
  by_cases t : eligible r .H3
  · exact ⟨.H3,by intro b; cases b <;> simp [h,t,light]⟩
  exact ⟨.L,by intro b; cases b <;> simp [h,t,light]⟩

include hw wv vu in
theorem assigned_pair {a b : Label} (ab : a ≠ b)
    (rs : List X) (A : Fin rs.length → Label) (two : ∀ t, A t = a ∨ A t = b)
    (ok : ∀ t, eligible (rs.get t) (A t)) (default : X) :
    ∃ O e, Phase.Path (pairDist D w v u a b) O (rs.map (hit2S eligible a b)) e
      (NNReal.toReal (Travel.assigned (sideMetric D w v u hw wv vu) (List.finRange rs.length)
        rs.get A a + Travel.assigned (sideMetric D w v u hw wv vu) (List.finRange rs.length)
        rs.get A b)) := by
  let c := fun t => decide (A t = b)
  have ea : (fun t => !(c t)) = (fun t => decide (A t = a)) := by
    funext t
    rcases two t with h|h <;> simp [c,h,ab,Ne.symm ab]
  have hh (t : Fin rs.length) (_ : t ∈ List.finRange rs.length) (s : Pair X)
      (e : s (c t) = rs.get t) : hit2S eligible a b (rs.get t) s := by
    have he := ok t
    rcases two t with h|h
    · rw [h] at he
      exact Or.inl ⟨by simpa [c,h,ab] using e,he⟩
    · rw [h] at he
      exact Or.inr ⟨by simpa [c,h] using e,he⟩
  obtain ⟨e,path⟩ := route_path (fun x y => price w v u a * D.d x y)
    (fun x y => price w v u b * D.d x y) (by simp [D.zero]) (by simp [D.zero])
    rs.get c (hit2S eligible a b) (List.finRange rs.length) hh default default
  rw [get_range,ea] at path
  simp only [NNReal.coe_add,Travel.assigned,travel_length]
  exact ⟨_,e,path⟩

include hw wv vu in
theorem splice5 {rs : List X} {F : State X → ℝ} {z : Nat → State X}
    (light : ∀ x, eligible x .L)
    (unique : ∀ x, ¬(eligible x .H2 ∧ eligible x .H3))
    (free : Phase.FreeWork (three D w v u) (rs.map (hit3S eligible)) F)
    (ind : Phase.Independent (three D w v u) F z 5) :
    ∃ (a b : Label) (O e : Pair X) (P : ℝ), a ≠ b ∧
      Phase.Path (pairDist D w v u a b) O (rs.map (hit2S eligible a b)) e P ∧
      P ≤ 2 * Phase.sum (fun i => F (z i)) 5 := by
  classical
  obtain ⟨p,hp,e,le⟩ := trajectories D w v u hw wv vu free z
  let T := Fin rs.length
  let ts := List.finRange rs.length
  let ids := List.range 5
  let d := sideMetric D w v u hw wv vu
  choose side sides using fun t : T => eligibility light unique (rs.get t)
  have sv (i : Nat) (t : T) : ∃ a, sliced p i t a = rs.get t ∧ eligible (rs.get t) a :=
    hp i t t.isLt
  choose f serv legal using sv
  have lg : ServerCover.Legal ids f side :=
    fun i _ t => (sides t (f i t)).mp (legal i t)
  have small : ∀ a x y, (d .L).d x y ≤ (d a).d x y := by
    intro a x y
    exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_right
      (price_min w v u wv vu a) (RealSplice.distance_nonnegative D x y))
  let fare := Travel.price d (sliced p) z ts
  have pay (i : Nat) : (fare i : ℝ) ≤ F (z i) :=
    (sliced_price D w v u hw wv vu rs.length p z e i).le.trans (le i)
  have far : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j →
      ¬Travel.apartCost d z i j ≤ fare i + fare j := by
    intro i hi j hj ne fail
    apply ind i j (List.mem_range.mp hi) (List.mem_range.mp hj) ne
    have bound := NNReal.coe_le_coe.mpr fail
    rw [NNReal.coe_add,sliced_dist] at bound
    exact bound.trans (add_le_add (pay i) (pay j))
  obtain ⟨a,b,A,ne,tw,legalA,charge⟩ := Travel.SideExact.side_splice d (sliced p) ts rs.get z
    small List.mem_finRange List.nodup_range (by simp [ids]) lg (fun i _ t => serv i t) far
  obtain ⟨O,E,path⟩ := assigned_pair D w v u hw wv vu ne rs A tw
    (fun t => (sides t _).mpr (legalA t)) (z 0 .L)
  refine ⟨a,b,O,E,_,ne,path,?_⟩
  have budget : NNReal.toReal (Travel.total ids fare) ≤ Phase.sum (fun i => F (z i)) 5 := by
    rw [travel_total]
    exact range_sum_mono pay
  rw [two_mul]
  exact (NNReal.coe_le_coe.mpr charge).trans (add_le_add budget budget)

include hw wv vu in
theorem splice5_cost {rs : List X} {F : State X → ℝ} {z : Nat → State X} {β : ℝ}
    (light : ∀ x, eligible x .L)
    (unique : ∀ x, ¬(eligible x .H2 ∧ eligible x .H3))
    (free : Phase.FreeWork (three D w v u) (rs.map (hit3S eligible)) F)
    (ind : Phase.Independent (three D w v u) F z 5)
    (bench : sideCost D w v u eligible rs β) :
    β ≤ 2 * Phase.sum (fun i => F (z i)) 5 := by
  obtain ⟨a,b,O,e,P,ne,path,pay⟩ := splice5 D w v u hw wv vu light unique free ind
  exact (bench.2 a b ne O e P path).trans pay

end PairBridge
