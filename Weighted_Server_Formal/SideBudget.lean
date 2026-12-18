import SideBridge
import ProductFree
import OnlineDoubling

/-!
Attainment and superadditivity of the two benchmarks in Section 6.
The minimum on disjoint sides only ranges over pairs eligible for all
the requests in the input. The light label guarantees a nonempty menu.
-/
noncomputable section
namespace PairBridge
open ServerCover

variable {X : Type} (D : Transfer.Dist X ℝ) (w v u : ℝ)
  (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)
  {eligible : X → Label → Prop}

theorem dist_laws : Phase.DistLaws D.d :=
  ⟨RealSplice.distance_nonnegative D,D.zero,D.sym,D.tri⟩

theorem unrestricted :
    hit3S (fun _ _ => True) = (Online.serves : X → State X → Prop) := by
  funext r x
  simp [hit3S,Online.serves]

include hw wv vu in
theorem side_regular (light : ∀ x, eligible x .L) :
    Online.Regular (three D w v u) (hit3S eligible) (fun _ => True) := by
  classical
  apply Online.regular_of_gated (three_laws D w v u hw (hw.trans wv) ((hw.trans wv).trans vu))
  intro _ _ r _ x
  let move := fun a : Label => fun i : Label => if i = a then r else x i
  let opts := (Travel.labels.filter fun a => decide (eligible r a)).map move
  have mem (a : Label) (h : eligible r a) : move a ∈ opts := by
    apply List.mem_map.mpr
    exact ⟨a,List.mem_filter.mpr ⟨by cases a <;> simp [Travel.labels],decide_eq_true h⟩, rfl⟩
  refine ⟨opts,List.ne_nil_of_mem (mem .L (light _)),?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ⟨a,by simp [move],of_decide_eq_true (List.mem_filter.mp ha).2⟩
  · rintro z ⟨a,he,h⟩
    refine ⟨move a,mem a h,?_⟩
    cases a <;> simp [move,three,D.zero,he] <;> linarith

include hw wv vu in
theorem three_regular :
    Online.Regular (three D w v u) Online.serves (fun _ => True) := by
  rw [←unrestricted]
  exact side_regular D w v u hw wv vu (fun _ => trivial)

include hw wv in
theorem free_pair_exists [Nonempty X] (rs : List X) :
    ∃ P, Online.freeCost (two D w v) Online.serves rs P := by
  let cost := fun b : Bool => if b then v else w
  have eq : two D w v = Online.weighted cost D.d := by
    funext x y
    simp [two,Online.weighted,Fintype.sum_bool,cost,add_comm]
  rw [eq]
  exact Online.weighted_free (dist_laws D) (by
    intro i
    cases i with
    | false => exact hw
    | true => exact hw.trans wv) rs

include hw wv vu in
theorem fixed_pair_exists [Nonempty X] (a b : Label)
    (rs : List X) (valid : ∀ r ∈ rs, eligible r a ∨ eligible r b) :
    ∃ P, Online.freeCost (pairDist D w v u a b) (hit2S eligible a b) rs P := by
  classical
  let tag := fun i : Bool => if i then b else a
  let d := fun i x y => price w v u (tag i) * D.d x y
  let U := fun (r : X) (i : Bool) => if eligible r (tag i) then [r] else []
  have met (i : Bool) : Phase.DistLaws (d i) :=
    Online.scaled_laws (dist_laws D) (hw.trans (price_min w v u wv vu (tag i)))
  have named (r : X) (hr : r ∈ rs) : ∃ i y, y ∈ U r i := by
    rcases valid r hr with h|h
    · exact ⟨false,r,by simp [U,tag,h]⟩
    · exact ⟨true,r,by simp [U,tag,h]⟩
  have dEq : pairDist D w v u a b = Online.productDist (X:=fun _ : Bool => X) d := by
    funext x y
    simp [Online.productDist,Fintype.sum_bool,pairDist,two,d,tag,add_comm]
  have hEq : hit2S eligible a b =
      (fun r => Online.productHit (X:=fun _ : Bool => X) (U r)) := by
    funext r x
    apply propext
    constructor
    · rintro (⟨h,e⟩ | ⟨h,e⟩)
      · exact ⟨false,by simp [U,tag,e,h]⟩
      · exact ⟨true,by simp [U,tag,e,h]⟩
    · rintro ⟨i,h⟩
      cases i
      · by_cases e : eligible r a
        · exact Or.inl ⟨by simpa [U,tag,e] using h,e⟩
        · simp [U,tag,e] at h
      · by_cases e : eligible r b
        · exact Or.inr ⟨by simpa [U,tag,e] using h,e⟩
        · simp [U,tag,e] at h
  rw [dEq,hEq]
  exact Online.product_free (X:=fun _ : Bool => X) (d:=d) met (U:=U) named

include hw wv vu in
theorem side_exists [Nonempty X] (light : ∀ x, eligible x .L) (rs : List X) :
    ∃ P, sideCost D w v u eligible rs P := by
  classical
  let poss := fun p : Label × Label =>
    p.1 ≠ p.2 ∧ ∀ r ∈ rs, eligible r p.1 ∨ eligible r p.2
  let opts := (Travel.labels.product Travel.labels).filter fun p => decide (poss p)
  have mem (a b : Label) (h : poss (a,b)) : (a,b) ∈ opts := by
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨?_,?_⟩,decide_eq_true h⟩
    · cases a <;> simp [Travel.labels]
    · cases b <;> simp [Travel.labels]
  have good (p : Label × Label) (h : p ∈ opts) : poss p :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have ok (p : Label × Label) (h : p ∈ opts) :=
    fixed_pair_exists D w v u hw wv vu p.1 p.2 rs (good p h).2
  let cost := fun p => if h : p ∈ opts then (ok p h).choose else 0
  have pay (p : Label × Label) (h : p ∈ opts) :
      Online.freeCost (pairDist D w v u p.1 p.2) (hit2S eligible p.1 p.2) rs (cost p) := by
    simp only [cost,dif_pos h]
    exact (ok p h).choose_spec
  have ne := List.ne_nil_of_mem (mem .L .H2 ⟨by decide,fun r _ => Or.inl (light r)⟩)
  obtain ⟨p,hp,minimum⟩ := Phase.gated_min_list le_total opts ne cost
  refine ⟨cost p,⟨p.1,p.2,(good p hp).1,pay _ hp⟩,?_⟩
  intro a b ab x y P path
  have legal : poss (a,b) := by
    refine ⟨ab,?_⟩
    intro r hr
    obtain ⟨z,hz,_⟩ := OnlineDoubling.witness (pair_laws D w v u hw wv vu a b) path
      (List.mem_map.mpr ⟨r,hr,rfl⟩)
    exact hz.imp And.right And.right
  have e := mem _ _ legal
  exact (minimum _ e).trans ((pay _ e).2 _ _ _ path)

include hw wv vu in
theorem side_nn {rs : List X} {P : ℝ} (h : sideCost D w v u eligible rs P) : 0 ≤ P := by
  obtain ⟨a,b,_,⟨x,y,t⟩,_⟩ := h.1
  have m := pair_laws D w v u hw wv vu a b
  exact (m.nn x y).trans (t.direct m)

theorem side_super {rs ts : List X} {P Q R : ℝ}
    (p : sideCost D w v u eligible rs P) (q : sideCost D w v u eligible ts Q)
    (r : sideCost D w v u eligible (rs ++ ts) R) : P+Q ≤ R := by
  obtain ⟨a,b,ab,⟨x,y,t⟩,_⟩ := r.1
  obtain ⟨z,u',v',t1,t2,eq⟩ := t.split_aux (rs.map (hit2S eligible a b))
    (ts.map (hit2S eligible a b)) List.map_append
  rw [←eq]
  exact add_le_add (p.2 a b ab x z u' t1) (q.2 a b ab z y v' t2)

end PairBridge
