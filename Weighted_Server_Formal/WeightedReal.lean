import WalkerTransfer
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
Direct weighted splicing over nonnegative real distances and prices.
All counts, frame projections and counting lemmas are reused from
Weighted. Only ball centers are restricted to a finite support, which
contains the requests. Radii and potentials are attained because all
tests use finitely many distances.
-/
namespace WeightedReal
open Classical NNReal
open WeightedSplice (count mono hit cover allCount F crowd pin many good Stage needs Row served disjoint)

noncomputable section
set_option maxHeartbeats 1000000
variable {I X T : Type}

structure Metric (X : Type) extends Transfer.Dist X ℝ≥0 where
  centers : List X

local macro "nnlinear" : tactic =>
  `(tactic| (simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_zero] at *; linarith))

private theorem add_zero_iff {x y : ℝ≥0} : x + y = 0 ↔ x = 0 ∧ y = 0 :=
  add_eq_zero_iff_of_nonneg (zero_le _) (zero_le _)

private theorem leastRadius (costs : List ℝ≥0) {P : ℝ≥0 → Prop}
    (stable : ∀ r s, (∀ c ∈ costs, c ≤ r → c ≤ s) → P r → P s)
    (some : ∃ r, P r) : ∃ r, P r ∧ ∀ a, P a → r ≤ a := by
  let S := insert (0 : ℝ≥0) costs.toFinset
  have cut (r : ℝ≥0) (h : P r) : ∃ t ∈ S, P t ∧ t ≤ r := by
    let T := S.filter (· ≤ r)
    have ne : T.Nonempty := ⟨0, by simp [T,S]⟩
    have mem := Finset.mem_filter.mp (T.max'_mem ne)
    refine ⟨T.max' ne,mem.1,stable r _ ?_ h,mem.2⟩
    intro c hc le
    exact Finset.le_max' T c (Finset.mem_filter.mpr ⟨by simp [S,hc],le⟩)
  let V := S.filter P
  obtain ⟨r,h⟩ := some
  obtain ⟨t,m,p,_⟩ := cut r h
  have ne : V.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨m,p⟩⟩
  refine ⟨V.min' ne,(Finset.mem_filter.mp (V.min'_mem ne)).2,?_⟩
  intro u hu
  obtain ⟨v,m,p,l⟩ := cut u hu
  exact (Finset.min'_le V v (Finset.mem_filter.mpr ⟨m,p⟩)).trans l

def total (A : List I) (f : I → ℝ≥0) := (A.map f).sum
theorem part {A : List I} {i : I} (f : I → ℝ≥0) (hi : i ∈ A) : f i ≤ total A f := by
  induction A with
  | nil => simp at hi
  | cons a t ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hi with hi | hi
    · subst i; exact le_add_right le_rfl
    specialize ih hi
    exact le_add_left ih

theorem plus {A : List I} {f g h : I → ℝ≥0}
    (le : ∀ i ∈ A, f i ≤ g i + h i) : total A f ≤ total A g + total A h := by
  induction A with
  | nil => simp [total]
  | cons a t ih =>
    specialize ih (fun i hi => le i (by simp [hi]))
    have u := le a (by simp)
    simp only [total,List.map_cons,List.sum_cons] at *
    nnlinear

variable (D : Metric X) (A : List I) (g : Nat)

def dist (p q : I → X) := total A (fun i => D.d (p i) (q i))
def H (f f' : F I X) := dist D A f.h f'.h
def L (f f' : F I X) := dist D A f.l f'.l

theorem distTri (p q r : I → X) : dist D A p r ≤ dist D A p q + dist D A q r :=
  plus (fun i _ => D.tri (p i) (q i) (r i))

theorem distSym (p q : I → X) : dist D A p q = dist D A q p := by
  unfold dist
  congr 1
  funext i
  exact D.sym _ _

theorem pinsClose {f k : F I X} (a : pin A f) (b : pin A k) : D.d f.x k.x ≤ H D A f k := by
  unfold pin crowd at a b
  obtain ⟨i,hi,ei,ej⟩ := hit (A:=A) (p:=fun i => f.h i = f.x)
    (q:=fun i => k.h i = k.x) (by omega)
  rw [← ei, ← ej]
  exact part (fun a => D.d (f.h a) (k.h a)) hi

def near (f : F I X) (z : X) (r : ℝ≥0) :=
  2*g+1 ≤ count A (fun i => D.d z (f.h i) ≤ r)

def ball (f : F I X) (y : X) (r : ℝ≥0) :=
  A.length ≤ count A (fun i => f.h i = f.x ∨ D.d y (f.h i) ≤ r) + 2*g

-- Quantify over every feasible radius. This is equivalent to testing
-- the minimum, and simplifies the argument for each light charge.
def allowed (f : F I X) (z : X) : Prop :=
  z = f.x ∨ (¬ pin A f ∧ (many A g f → ∀ y r, y ∈ f.x :: D.centers → ball D A g f y r →
    2*g+1 ≤ count A (fun i => f.h i ≠ f.x ∧ D.d z (f.h i) ≤ 3*r)))

theorem nearExists (hM : 8*g < A.length) (f : F I X) (z : X) :
    ∃ r, near D A g f z r ∧ ∀ a, near D A g f z a → r ≤ a := by
  apply leastRadius (A.map (fun i => D.d z (f.h i)))
  · intro r s h hr
    exact Nat.le_trans hr (mono (fun i hi e => h _ (List.mem_map.mpr ⟨i,hi,rfl⟩) e))
  let cost := fun i => D.d z (f.h i)
  refine ⟨total A cost, ?_⟩
  unfold near
  rw [allCount (fun i hi => part cost hi)]
  omega

def phi (f : F I X) (z : X) : ℝ≥0 :=
  if h : 8*g < A.length then Classical.choose (nearExists D A g h f z) else 0

theorem phiSpec (hM : 8*g < A.length) (f : F I X) (z : X) :
    near D A g f z (phi D A g f z) ∧ ∀ a, near D A g f z a → phi D A g f z ≤ a := by
  rw [phi, dif_pos hM]
  exact Classical.choose_spec (nearExists D A g hM f z)

theorem phiZero (hM : 8*g < A.length) (f : F I X) (b : many A g f) :
    phi D A g f f.x = 0 := by
  apply le_antisymm _ (zero_le _)
  apply (phiSpec D A g hM _ _).2
  apply Nat.le_trans b
  apply mono
  intro i _ hi
  simp [hi, D.zero]

theorem phiStep (hM : 8*g < A.length) (f k : F I X) (z : X) :
    phi D A g k z ≤ phi D A g f z + H D A f k := by
  apply (phiSpec D A g hM _ _).2
  apply Nat.le_trans (phiSpec D A g hM f z).1
  apply mono
  intro i hi le
  exact le_trans (D.tri z (f.h i) (k.h i)) (add_le_add le (part (fun a => D.d (f.h a) (k.h a)) hi))

theorem bestBall (f : F I X) :
    ∃ y r, ball D A g f y r ∧ ∀ z u, z ∈ f.x :: D.centers → ball D A g f z u → r ≤ u := by
  let S := f.x :: D.centers
  let C := S.flatMap (fun y => A.map (fun i => D.d y (f.h i)))
  let P := fun r => ∃ y ∈ S, ball D A g f y r
  have found : ∃ r, P r := by
    let cost := fun i => D.d f.x (f.h i)
    refine ⟨total A cost,f.x,by simp [S],?_⟩
    unfold ball
    rw [allCount (fun i hi => Or.inr (part cost hi))]
    omega
  have stable : ∀ r s, (∀ c ∈ C, c ≤ r → c ≤ s) → P r → P s := by
    rintro r s test ⟨y,hy,h⟩
    refine ⟨y,hy,Nat.le_trans h (Nat.add_le_add_right ?_ _)⟩
    apply mono
    intro i hi e
    exact Or.imp_right (test _ (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨i,hi,rfl⟩⟩)) e
  obtain ⟨r,⟨y,_,hy⟩,min⟩ := leastRadius C stable found
  exact ⟨y,r,hy,fun z u mem hu => min u ⟨z,mem,hu⟩⟩

theorem bestCrowd (hM : 8*g < A.length) {f : F I X} {y : X} {r : ℝ≥0}
    (unp : ¬ pin A f) (hy : ball D A g f y r) :
    2*g+1 ≤ count A (fun i => f.h i ≠ f.x ∧ D.d y (f.h i) ≤ r) := by
  have w := cover (A:=A) (r:=fun i => f.h i = f.x ∨ D.d y (f.h i) ≤ r)
      (p:=fun i => f.h i = f.x) (q:=fun i => f.h i ≠ f.x ∧ D.d y (f.h i) ≤ r)
      (by intro i hi hx; by_cases c : f.h i = f.x
          · exact Or.inl c
          exact Or.inr ⟨c,hx.resolve_left c⟩)
  unfold pin crowd at unp
  unfold ball at hy
  omega

theorem evict (hM : 8*g < A.length) (f : F I X) (z : X) (unp : ¬ pin A f) :
    ∃ w, allowed D A g f w ∧ D.d z w + 2*phi D A g f w ≤ 2*phi D A g f z := by
  by_cases ok : allowed D A g f z
  · exact ⟨z,ok,by rw [D.zero,zero_add]⟩
  have big : many A g f := by
    apply Classical.byContradiction; intro h
    exact ok (Or.inr ⟨unp, fun u => False.elim (h u)⟩)
  by_cases close : D.d z f.x ≤ phi D A g f z
  · exact ⟨f.x,Or.inl rfl,by rw [phiZero D A g hM f big];simp;exact close.trans (le_mul_of_one_le_left (zero_le _) (by norm_num))⟩
  obtain ⟨y,r,hy,min⟩ := bestBall D A g f
  have nearZ := (phiSpec D A g hM f z).1
  unfold near at nearZ
  have far : 3*r < phi D A g f z := by
    apply lt_of_not_ge
    intro le
    apply ok
    refine Or.inr ⟨unp, fun _ u v hu hv => Nat.le_trans nearZ ?_⟩
    apply mono
    intro i hi h
    have rr := min u v hu hv
    exact ⟨fun e => close (by rw [← e];exact h),by nnlinear⟩
  have rball := bestCrowd D A g hM unp hy
  have pos : allowed D A g f y := by
    refine Or.inr ⟨unp, fun _ u v hu hv => Nat.le_trans rball ?_⟩
    apply mono
    intro i hi h
    have rr := min u v hu hv
    exact ⟨h.1, by exact h.2.trans (rr.trans (le_mul_of_one_le_left (zero_le _) (by norm_num)))⟩
  have phiy : phi D A g f y ≤ r := by
    apply (phiSpec D A g hM _ _).2
    exact Nat.le_trans rball (mono (fun _ _ h => h.2))
  unfold ball at hy
  obtain ⟨i,hi,hz,h⟩ := hit (A:=A) (p:=fun i => D.d z (f.h i) ≤ phi D A g f z)
    (q:=fun i => f.h i = f.x ∨ D.d y (f.h i) ≤ r) (by omega)
  have yy := h.resolve_left (fun e => close (by rw [← e]; exact hz))
  have t := D.tri z (f.h i) y
  rw [D.sym (f.h i) y] at t
  exact ⟨y,pos,by nnlinear⟩

/-- The walkers using light at f and heavy at k. -/
def switched (f k : F I X) (i : I) : Prop := f.l i = f.x ∧ k.h i = k.x

/-- Outside the first request, at most 2g heavy servers fail to belong
to this switch group. Count the walkers missing either endpoint. -/
theorem switchCount (f k : F I X) (a : good A g f) (b : good A g k)
    (dis : ∀ i ∈ A, f.l i = f.x → k.l i ≠ k.x) :
    A.length ≤ count A (fun i => f.h i = f.x ∨ switched f k i) + 2*g := by
  let miss := fun i => ¬(k.l i = k.x ∨ k.h i = k.x)
  have t := disjoint (A:=A) (p:=miss) (q:=fun i => k.l i = k.x ∨ k.h i = k.x)
    (fun i _ h => h)
  have s : count A (fun i => f.l i = f.x ∨ f.h i = f.x) ≤
      count A (fun i => f.h i = f.x ∨ switched f k i) + count A miss := by
    apply cover
    intro i hi hold
    rcases hold with hl|hh
    · by_cases kh : k.h i = k.x
      · exact Or.inl (Or.inr ⟨hl,kh⟩)
      exact Or.inr (fun h => dis i hi hl (h.resolve_right kh))
    exact Or.inl (Or.inl hh)
  unfold good at a b
  omega

def group (f k : F I X) (i : I) : ℝ≥0 :=
  if switched f k i then D.d (f.h i) (k.h i) else 0

theorem groupSum (f k : F I X) (dis : ∀ i ∈ A, f.h i = f.x → k.h i ≠ k.x) :
    total A (group D f k) + total A (group D k f) ≤ H D A f k := by
  induction A with
  | nil => simp [total,H,dist]
  | cons a t ih =>
    specialize ih (fun i hi => dis i (by simp [hi]))
    have le : group D f k a + group D k f a ≤ D.d (f.h a) (k.h a) := by
      have no := dis a (by simp)
      unfold group
      by_cases h : switched k f a
      · rw [if_neg (show ¬switched f k a from fun e => no h.2 e.2), if_pos h, D.sym (k.h a) _]
        simp
      rw [if_neg h]
      split <;> simp
    simp only [total,H,dist,List.map_cons,List.sum_cons] at ih ⊢
    nnlinear

theorem crossing (hM : 8*g < A.length) (f k : F I X) (a : good A g f) (b : good A g k)
    {z w : X} (az : allowed D A g f z) (aw : allowed D A g k w)
    (center : k.x ∈ D.centers)
    (nz : z ≠ f.x) (nw : w ≠ k.x)
    (dis : ∀ i ∈ A, f.l i = f.x → k.l i ≠ k.x) :
    D.d z k.x ≤ 4 * total A (group D f k) := by
  have c := switchCount A g f k a b dis
  have u := (aw.resolve_left nw).1
  have big : many A g f := by
    have h := cover (A:=A) (p:=fun i => f.h i = f.x) (q:=fun i => k.h i = k.x)
      (r:=fun i => f.h i = f.x ∨ switched f k i) (fun _ _ h => Or.imp_right And.right h)
    unfold pin crowd at u
    unfold many crowd
    omega
  let R := total A (group D f k)
  have yy : ∀ i ∈ A, switched f k i → D.d k.x (f.h i) ≤ R := by
    intro i hi h
    have hp := part (group D f k) hi
    unfold group at hp
    rw [if_pos h, h.2, D.sym] at hp
    exact hp
  have valid : ball D A g f k.x R := by
    refine Nat.le_trans c (Nat.add_le_add_right ?_ _)
    apply mono
    intro i hi h
    exact Or.imp_right (yy i hi) h
  have cert := (az.resolve_left nz).2 big k.x R (List.mem_cons_of_mem _ center) valid
  obtain ⟨i,hi,⟨ni,di⟩,h⟩ := hit (A:=A)
     (p:=fun i => f.h i ≠ f.x ∧ D.d z (f.h i) ≤ 3*R)
     (q:=fun i => f.h i = f.x ∨ switched f k i) (by omega)
  have nearK := yy i hi (h.resolve_left ni)
  have t := D.tri z (f.h i) k.x
  rw [D.sym (f.h i) _] at t
  change D.d z k.x ≤ 4*R
  nnlinear

def edge (s t : Stage I X) :=
  L D A s.1 t.1 + 4 * H D A s.1 t.1 + D.d s.2 t.2

theorem edgeTri (s t u : Stage I X) :
    edge D A s u ≤ edge D A s t + edge D A t u := by
  have h := distTri D A s.1.h t.1.h u.1.h
  have l := distTri D A s.1.l t.1.l u.1.l
  have z := D.tri s.2 t.2 u.2
  unfold edge L H
  nnlinear

def valid (s : Stage I X) := good A g s.1 ∧ s.1.x ∈ D.centers ∧ allowed D A g s.1 s.2

theorem lightCharge (hM : 8*g < A.length) (s t : Stage I X)
    (a : valid D A g s) (b : valid D A g t) (ns : needs s) (nt : needs t) :
    D.d s.1.x t.1.x ≤ edge D A s t := by
  rcases s with ⟨f,z⟩
  rcases t with ⟨k,w⟩
  simp only [valid, needs, edge] at *
  by_cases hl : ∃ i ∈ A, f.l i = f.x ∧ k.l i = k.x
  · obtain ⟨i, hi, e, e'⟩ := hl
    have p : D.d (f.l i) (k.l i) ≤ L D A f k := part (fun j => D.d (f.l j) (k.l j)) hi
    rw [e,e'] at p
    exact le_add_right (le_add_right p)
  by_cases hh : ∃ i ∈ A, f.h i = f.x ∧ k.h i = k.x
  · obtain ⟨i, hi, e, e'⟩ := hh
    have p : D.d (f.h i) (k.h i) ≤ H D A f k := part (fun j => D.d (f.h j) (k.h j)) hi
    rw [e,e'] at p
    exact le_add_right (le_add_left (p.trans (le_mul_of_one_le_left (zero_le _) (by norm_num))))
  have cs := crossing D A g hM f k a.1 b.1 a.2.2 b.2.2 b.2.1 ns nt
    (fun i hi hx hy => hl ⟨i,hi,hx,hy⟩)
  have ct := crossing D A g hM k f b.1 a.1 b.2.2 a.2.2 a.2.1 nt ns
    (fun i hi hy hx => hl ⟨i,hi,hx,hy⟩)
  have sum := groupSum D A f k (fun i hi hx hy => hh ⟨i,hi,hx,hy⟩)
  have t := D.tri f.x w k.x
  have u := D.tri w z k.x
  rw [D.sym f.x w] at t
  rw [D.sym w z] at u
  have hp := zero_le (L D A f k)
  nnlinear

def path (c : T → T → ℝ≥0) : List T → ℝ≥0
 | [] => 0
 | [_] => 0
 | x :: y :: t => c x y + path c (y :: t)

theorem path_map {U : Type} (c : U → U → ℝ≥0) (l : List T) (f : T → U) :
    path c (l.map f) = path (fun i j => c (f i) (f j)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact congrArg (fun k => c (f a) (f b) + k) ih

def heavyLen (s : List (Stage I X)) := path (fun x y => D.d x.2 y.2) s

/-- Run forwards from a position z with no later pin. -/
theorem openRun (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X) (z : X)
    (free : ∀ p ∈ fs, ¬pin A p) :
    ∃ ws : List (Stage I X), ws.map Prod.fst = fs ∧
      (∀ w ∈ ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 2 * path (H D A) (f::fs) + 2 * phi D A g f z := by
  induction fs generalizing f z with
  | nil => exact ⟨[],rfl,by simp,zero_le _⟩
  | cons k t ih =>
    obtain ⟨y,hy,move⟩ := evict D A g hM k z (free k (by simp))
    obtain ⟨ws,pr,va,len⟩ := ih k y (fun p hp => free p (List.mem_cons_of_mem _ hp))
    refine ⟨(k,y)::ws,by simp [pr],?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w; exact hy
      exact va w h
    have drift := phiStep D A g hM f k z
    change D.d z y + heavyLen D ((k,y)::ws) ≤
      2 * (H D A f k + path (H D A) (k::t)) + 2 * phi D A g f z
    nnlinear

/-- Starting at a pin, the reserve K records movement of the constructed
path since the previous pin plus the total heavy travel over those steps.
On a free step add both lengths to K. At a pin, spend the reserve on the
jump, using intersection of the two majorities, and reset it to zero.
Counting the free step both in the path and in K doubles its potential
charge. The total bound is therefore 4Λ + Λ. -/
theorem follow (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X) (z : X) (K : ℝ≥0)
    (reserve : ∀ k ∈ fs, pin A k → D.d z k.x ≤ K + H D A f k) :
    ∃ ws : List (Stage I X), ws.map Prod.fst = fs ∧
      (∀ w ∈ ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 5 * path (H D A) (f::fs) + K + 4 * phi D A g f z := by
  induction fs generalizing f z K with
  | nil => exact ⟨[], rfl, by simp, zero_le _⟩
  | cons k t ih =>
    by_cases last : ∀ p ∈ k::t, ¬pin A p
    · obtain ⟨ws,pr,va,len⟩ := openRun D A g hM (k::t) f z last
      refine ⟨ws,pr,va,?_⟩
      have h0 := zero_le (path (H D A) (f::k::t))
      have p0 := zero_le (phi D A g f z)
      have k0 := zero_le K
      nnlinear
    have ex : ∃ y R, allowed D A g k y ∧
        (∀ p ∈ t, pin A p → D.d y p.x ≤ R + H D A k p) ∧
        D.d z y + R + 4 * phi D A g k y ≤ 5 * H D A f k + K + 4 * phi D A g f z := by
      by_cases b : pin A k
      · have big : many A g k := by unfold pin at b; unfold many; omega
        have rr := reserve k (by simp) b
        refine ⟨k.x, 0, Or.inl rfl, fun p _ pb => ?_, ?_⟩
        · simpa using pinsClose D A b pb
        rw [phiZero D A g hM k big]
        have x0 := zero_le (H D A f k)
        have y0 := zero_le (phi D A g f z)
        nnlinear
      obtain ⟨y,hy,le⟩ := evict D A g hM k z b
      have drift := phiStep D A g hM f k z
      refine ⟨y, K + H D A f k + D.d z y, hy, ?_, by nnlinear⟩
      intro p hp pb
      have rr := reserve p (by simp [hp]) pb
      have tr : H D A f p ≤ H D A f k + H D A k p := distTri D A _ _ _
      have u := D.tri y z p.x
      rw [D.sym y z] at u
      nnlinear
    obtain ⟨y,R,hy,rs,pay⟩ := ex
    obtain ⟨ws,pr,va,len⟩ := ih k y R rs
    refine ⟨(k,y)::ws, by simp [pr], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w; exact hy
      exact va w h
    change D.d z y + heavyLen D ((k,y)::ws) ≤
      5 * (H D A f k + path (H D A) (k::t)) + K + 4*phi D A g f z
    nnlinear

/-- With no pins, start at the first request holding at least r heavy
servers and keep that position throughout the unrestricted prefix.
If there is no such request the entire path is constant. -/
theorem withoutPins (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X)
    (free : ∀ p ∈ f::fs, ¬pin A p) :
    ∃ (z : X) (ws : List (Stage I X)), ws.map Prod.fst = fs ∧
      (∀ w ∈ (f,z)::ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 2 * path (H D A) (f::fs) := by
  induction fs generalizing f with
  | nil =>
    refine ⟨f.x,[],rfl,?_,zero_le _⟩
    intro w hw
    simp at hw
    subst w
    exact Or.inl rfl
  | cons k t ih =>
    have tail : ∀ p ∈ k::t, ¬pin A p := fun p hp => free p (List.mem_cons_of_mem _ hp)
    by_cases b : many A g f
    · obtain ⟨ws,pr,va,len⟩ := openRun D A g hM (k::t) f f.x tail
      rw [phiZero D A g hM f b,mul_zero,add_zero] at len
      refine ⟨f.x,ws,pr,?_,len⟩
      intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w; exact Or.inl rfl
      exact va w h
    obtain ⟨y,ws,pr,va,len⟩ := ih k tail
    refine ⟨y,(k,y)::ws,by simp [pr],?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w
        exact Or.inr ⟨free f (by simp),fun m => False.elim (b m)⟩
      exact va w h
    change D.d y y + heavyLen D ((k,y)::ws) ≤
      2 * (H D A f k + path (H D A) (k::t))
    rw [D.zero,zero_add,mul_add]
    exact le_add_left len

theorem heavy (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X) :
    ∃ (z : X) (ws : List (Stage I X)), ws.map Prod.fst = fs ∧
      (∀ w ∈ (f,z)::ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 5 * path (H D A) (f::fs) ∧
      ((∃ p ∈ f::fs, pin A p) →
        heavyLen D ((f,z)::ws) + 2*phi D A g f z ≤ 5 * path (H D A) (f::fs)) := by
  induction fs generalizing f with
  | nil =>
    refine ⟨f.x,[], rfl, ?_, zero_le _, ?_⟩
    · intro w hw; simp at hw; subst w; exact Or.inl rfl
    intro b
    simp at b
    have big : many A g f := by unfold pin at b; unfold many; omega
    rw [phiZero D A g hM f big]
    simp [heavyLen,path]
  | cons k t ih =>
    by_cases b : pin A f
    · have big : many A g f := by unfold pin at b;unfold many; omega
      obtain ⟨ws,pr,va,len⟩ := follow D A g hM (k::t) f f.x 0
        (fun p _ pb => by simpa using pinsClose D A b pb)
      rw [phiZero D A g hM f big] at len
      refine ⟨f.x, ws, pr, ?_, by nnlinear, fun _ => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with e|h
        · subst w; exact Or.inl rfl
        exact va w h
      rw [phiZero D A g hM f big]
      nnlinear
    by_cases has : ∃ p ∈ k::t, pin A p
    · obtain ⟨y,ws,pr,va,_,len⟩ := ih k
      specialize len has
      obtain ⟨z,hz,move⟩ := evict D A g hM f y b
      have drift := phiStep D A g hM k f y
      have sym : H D A k f = H D A f k := distSym D A _ _
      rw [sym] at drift
      rw [D.sym y z] at move
      have pay : heavyLen D ((f,z)::(k,y)::ws) + 2*phi D A g f z ≤
          5*path (H D A) (f::k::t) := by
        change D.d z y + heavyLen D ((k,y)::ws) + 2*phi D A g f z ≤
          5*(H D A f k + path (H D A) (k::t))
        have x0 := zero_le (H D A f k)
        nnlinear
      refine ⟨z,(k,y)::ws,by simp [pr],?_,le_trans (le_add_right le_rfl) pay,fun _ => pay⟩
      intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w;exact hz
      exact va w h
    have free : ∀ p ∈ f::k::t, ¬pin A p := by
      intro p hp
      rcases List.mem_cons.mp hp with e|h
      · subst p; exact b
      exact fun hpin => has ⟨p,h,hpin⟩
    obtain ⟨z,ws,pr,va,len⟩ := withoutPins D A g hM (k::t) f free
    refine ⟨z,ws,pr,va,len.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le _)
    rintro ⟨p,hp,hpin⟩
    exact False.elim (free p hp hpin)

def lightLen (rs : List (Row I X)) := path (fun x y => D.d x.2 y.2) rs

theorem lightFlat (a : Stage I X) (t : List (Stage I X)) (z : X) :
    lightLen D ((a,z)::t.map (fun b => (b,z))) = 0 := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => exact add_zero_iff.mpr ⟨D.zero z, ih b⟩

theorem light (hM : 8*g < A.length) (ts : List (Stage I X)) (s : Stage I X)
    (ok : ∀ w ∈ s::ts, valid D A g w) :
    ∃ (z : X) (rs : List (Row I X)), rs.map Prod.fst = ts ∧
      (∀ r ∈ (s,z)::rs, served r) ∧
      lightLen D ((s,z)::rs) ≤ path (edge D A) (s::ts) ∧
      ((∃ y ∈ s::ts, needs y) → ∀ q, valid D A g q → needs q →
        D.d q.1.x z + lightLen D ((s,z)::rs) ≤ edge D A q s + path (edge D A) (s::ts)) := by
  induction ts generalizing s with
  | nil =>
    refine ⟨s.1.x, [], rfl, ?_,zero_le _,?_⟩
    · intro r hr; simp at hr;subst r;exact Or.inl rfl
    intro any q v n
    simp at any
    exact add_le_add_right (lightCharge D A g hM q s v (ok s (by simp)) n any) 0
  | cons t ts ih =>
    have vs := ok s (by simp)
    by_cases has : ∃ y ∈ t::ts, needs y
    · obtain ⟨z,rs,pr,va,len,ext⟩ := ih t (fun w hw => ok w (List.mem_cons_of_mem _ hw))
      specialize ext has
      by_cases n : needs s
      · have pay := ext s vs n
        refine ⟨s.1.x, (t,z)::rs,by simp [pr],?_,pay,?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with e|h
          · subst r;exact Or.inl rfl
          exact va r h
        intro _ q v hq
        exact add_le_add (lightCharge D A g hM q s v vs hq n) pay
      refine ⟨z,(t,z)::rs,by simp [pr],?_,?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with e|h
        · subst r;exact Or.inr (Classical.byContradiction n)
        exact va r h
      · change D.d z z + lightLen D ((t,z)::rs) ≤ edge D A s t + path (edge D A) (t::ts)
        rw [D.zero]
        rw [zero_add]; exact le_add_left len
      intro _ q v hq
      specialize ext q v hq
      have tri := edgeTri D A q s t
      change D.d q.1.x z + (D.d z z + lightLen D ((t,z)::rs)) ≤
        edge D A q s + (edge D A s t + path (edge D A) (t::ts))
      rw [D.zero]
      nnlinear
    refine ⟨s.1.x, (t::ts).map (fun r => (r,s.1.x)), by simp [Function.comp_def], ?_,
        by rw [lightFlat];simp,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with e|h
      · subst r;exact Or.inl rfl
      obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      subst r
      exact Or.inr (Classical.byContradiction (fun n => has ⟨p,hp,n⟩))
    intro any q v hq
    have n : needs s := by
      obtain ⟨p,hp,u⟩ := any
      rcases List.mem_cons.mp hp with e|h
      · subst p;exact u
      exact False.elim (has ⟨p,h,u⟩)
    rw [lightFlat]
    have ch := lightCharge D A g hM q s v vs hq n
    rw [add_zero]; exact le_add_right ch

theorem edgeSplit (ss : List (Stage I X)) :
    path (edge D A) ss =
     path (L D A) (ss.map Prod.fst) + 4*path (H D A) (ss.map Prod.fst) + heavyLen D ss := by
  induction ss with
  | nil => simp [heavyLen,path]
  | cons s t ih =>
    cases t with
    | nil => simp [heavyLen,path]
    | cons k ts =>
      change (L D A s.1 k.1 + 4*H D A s.1 k.1 + D.d s.2 k.2) +
        path (edge D A) (k::ts) =
        (L D A s.1 k.1 + path (L D A) ((k::ts).map Prod.fst)) +
        4*(H D A s.1 k.1 + path (H D A) ((k::ts).map Prod.fst)) +
        (D.d s.2 k.2 + heavyLen D (k::ts))
      rw [ih];ring

theorem combine {w v l h u z : ℝ≥0} (price : w ≤ v)
    (lightCost : u ≤ l+4*h+z) (heavyCost : z ≤ 5*h) :
    w*u + v*z ≤ 14*(w*l + v*h) := by
  have wu := mul_le_mul_of_nonneg_left lightCost (zero_le w)
  have vz := mul_le_mul_of_nonneg_left heavyCost (zero_le v)
  have wh := mul_le_mul_of_nonneg_right price (zero_le h)
  have wz := mul_le_mul_of_nonneg_right price (zero_le z)
  have wl := zero_le (w*l)
  nnlinear

-- Every family of walkers gives a free-start two-coordinate route.  Each
-- row stores ((the original input frame, new heavy), new light).
-- L and H sum the distances of all input walkers on each time step.
theorem weightedSplicing (w v : ℝ≥0) (price : w ≤ v) (hM : 8*g < A.length)
    (fs : List (F I X)) (ok : ∀ f ∈ fs, good A g f)
    (support : ∀ f ∈ fs, f.x ∈ D.centers) :
    ∃ rs : List (Row I X), (rs.map Prod.fst).map Prod.fst = fs ∧
      (∀ r ∈ rs, served r) ∧
      w*lightLen D rs + v*heavyLen D (rs.map Prod.fst) ≤
        14*(w*path (L D A) fs + v*path (H D A) fs) := by
  cases fs with
  | nil => exact ⟨[],rfl,by simp,by simp [path,heavyLen,lightLen]⟩
  | cons f t =>
    obtain ⟨z,ss,pr,va,len,_⟩ := heavy D A g hM t f
    have orig : ((f,z)::ss).map Prod.fst = f::t := by simp [pr]
    have validS : ∀ a ∈ (f,z)::ss, valid D A g a := by
      intro a ha
      exact ⟨ok a.1 (by rw [← orig]; exact List.mem_map.mpr ⟨a,ha,rfl⟩),
        support a.1 (by rw [← orig]; exact List.mem_map.mpr ⟨a,ha,rfl⟩),va a ha⟩
    obtain ⟨u,rs,p,serve,l,_⟩ := light D A g hM ss (f,z) validS
    have proj : (((f,z),u)::rs).map Prod.fst = (f,z)::ss := by simp [p]
    refine ⟨((f,z),u)::rs,by rw [proj,orig],serve,?_⟩
    rw [proj]
    rw [edgeSplit,orig] at l
    exact combine price l len

end
end WeightedReal
