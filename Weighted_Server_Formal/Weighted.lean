/-
Weighted splicing on arbitrary natural-valued pseudometrics.
A frame is one request with the entire input population's positions.
An output trace annotates every frame with two free-start positions.
The two integral prices w ≤ v allow arbitrary rational weight ratios.

WeightedReal and WeightedRoutes reuse the frame and counting definitions
below for their direct proof over nonnegative reals. Sharp uses the
integer-valued paths for the explicit four-point counterexample.
-/
import Std

namespace WeightedSplice

open Classical
noncomputable section
set_option maxHeartbeats 1000000

structure Metric (X : Type) where
  d : X → X → Nat
  refl : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

structure Frame (I X : Type) where
  x : X
  l : I → X
  h : I → X

variable {I X T : Type}

abbrev count (A : List I) (p : I → Prop) := A.countP (fun i => decide (p i))

theorem mono {A : List I} {p q : I → Prop}
    (h : ∀ i ∈ A, p i → q i) : count A p ≤ count A q := by
  apply List.countP_mono_left
  simpa using h

theorem disjoint {A : List I} {p q : I → Prop}
    (h : ∀ i ∈ A, p i → ¬ q i) : count A p + count A q ≤ A.length := by
  induction A with
  | nil => simp [count]
  | cons a t ih =>
    have n := h a (by simp)
    specialize ih (fun i hi => h i (by simp [hi]))
    by_cases ha : p a
    · simp [count, ha, n ha, List.countP_cons] at ih ⊢
      omega
    · by_cases hb : q a <;> simp [count, ha, hb, List.countP_cons] at ih ⊢ <;> omega

theorem hit {A : List I} {p q : I → Prop}
    (h : A.length < count A p + count A q) : ∃ i ∈ A, p i ∧ q i := by
  apply Classical.byContradiction
  intro n
  have u := disjoint (A := A) (p := p) (q := q) (fun i hi hp hq => n ⟨i, hi, hp, hq⟩)
  omega

theorem cover {A : List I} {p q r : I → Prop}
    (h : ∀ i ∈ A, r i → p i ∨ q i) : count A r ≤ count A p + count A q := by
  induction A with
  | nil => simp [count]
  | cons a t ih =>
    have n := h a (by simp)
    specialize ih (fun i hi => h i (by simp [hi]))
    by_cases ha : p a <;> by_cases hb : q a <;> by_cases hc : r a <;>
       simp [count, ha, hb, hc, List.countP_cons] at n ih ⊢ <;> omega

theorem allCount {A : List I} {p : I → Prop}
    (h : ∀ i ∈ A, p i) : count A p = A.length := by
  apply List.countP_eq_length.mpr
  simpa using h

def total (A : List I) (f : I → Nat) := (A.map f).sum
theorem part {A : List I} {i : I} (f : I → Nat) (hi : i ∈ A) : f i ≤ total A f := by
  induction A with
  | nil => simp at hi
  | cons a t ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hi with hi | hi
    · subst i; omega
    specialize ih hi
    omega

theorem plus {A : List I} {f g h : I → Nat}
    (le : ∀ i ∈ A, f i ≤ g i + h i) : total A f ≤ total A g + total A h := by
  induction A with
  | nil => simp [total]
  | cons a t ih =>
    specialize ih (fun i hi => le i (by simp [hi]))
    have u := le a (by simp)
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : ∃ m, m < n ∧ p m
    · obtain ⟨m,lt,hm⟩ := sm
      exact ih m lt hm
    exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => sm ⟨m,lt,hm⟩)⟩

variable (D : Metric X) (A : List I) (g : Nat)
abbrev F (I X : Type) := Frame I X

def crowd (f : F I X) := count A (fun i => f.h i = f.x)
def pin (f : F I X) := A.length < 2 * crowd A f
def many (f : F I X) := 2*g+1 ≤ crowd A f
def good (f : F I X) :=
  A.length ≤ count A (fun i => f.l i = f.x ∨ f.h i = f.x) + g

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

def near (f : F I X) (z : X) (r : Nat) :=
  2*g+1 ≤ count A (fun i => D.d z (f.h i) ≤ r)

def ball (f : F I X) (y : X) (r : Nat) :=
  A.length ≤ count A (fun i => f.h i = f.x ∨ D.d y (f.h i) ≤ r) + 2*g

-- Quantify over every feasible radius. This is equivalent to testing
-- the minimum, and simplifies the argument for each light charge.
def allowed (f : F I X) (z : X) : Prop :=
  z = f.x ∨ (¬ pin A f ∧ (many A g f → ∀ y r, ball D A g f y r →
    2*g+1 ≤ count A (fun i => f.h i ≠ f.x ∧ D.d z (f.h i) ≤ 3*r)))

theorem nearExists (hM : 8*g < A.length) (f : F I X) (z : X) :
    ∃ r, near D A g f z r ∧ ∀ a, near D A g f z a → r ≤ a := by
  apply least
  let cost := fun i => D.d z (f.h i)
  refine ⟨total A cost, ?_⟩
  unfold near
  rw [allCount (fun i hi => part cost hi)]
  omega

def phi (f : F I X) (z : X) : Nat :=
  if h : 8*g < A.length then Classical.choose (nearExists D A g h f z) else 0

theorem phiSpec (hM : 8*g < A.length) (f : F I X) (z : X) :
    near D A g f z (phi D A g f z) ∧ ∀ a, near D A g f z a → phi D A g f z ≤ a := by
  rw [phi, dif_pos hM]
  exact Classical.choose_spec (nearExists D A g hM f z)

theorem phiZero (hM : 8*g < A.length) (f : F I X) (b : many A g f) :
    phi D A g f f.x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (phiSpec D A g hM _ _).2
  apply Nat.le_trans b
  apply mono
  intro i _ hi
  simp [hi, D.refl]

theorem phiStep (hM : 8*g < A.length) (f k : F I X) (z : X) :
    phi D A g k z ≤ phi D A g f z + H D A f k := by
  apply (phiSpec D A g hM _ _).2
  apply Nat.le_trans (phiSpec D A g hM f z).1
  apply mono
  intro i hi le
  exact Nat.le_trans (D.tri z (f.h i) (k.h i)) (Nat.add_le_add le (part (fun a => D.d (f.h a) (k.h a)) hi))

theorem bestBall (f : F I X) :
    ∃ y r, ball D A g f y r ∧ ∀ z u, ball D A g f z u → r ≤ u := by
  have ex : ∃ r, ∃ y, ball D A g f y r := by
    let cost := fun i => D.d f.x (f.h i)
    refine ⟨total A cost, f.x, ?_⟩
    unfold ball
    rw [allCount (fun i hi => Or.inr (part cost hi))]
    omega
  obtain ⟨r,⟨y,hy⟩,min⟩ := least ex
  exact ⟨y,r,hy,fun z u hu => min u ⟨z,hu⟩⟩

theorem bestCrowd (hM : 8*g < A.length) {f : F I X} {y : X} {r : Nat}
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
  · exact ⟨z,ok,by rw [D.refl];omega⟩
  have big : many A g f := by
    apply Classical.byContradiction; intro h
    exact ok (Or.inr ⟨unp, fun u => False.elim (h u)⟩)
  by_cases close : D.d z f.x ≤ phi D A g f z
  · exact ⟨f.x,Or.inl rfl,by rw [phiZero D A g hM f big];omega⟩
  obtain ⟨y,r,hy,min⟩ := bestBall D A g f
  have nearZ := (phiSpec D A g hM f z).1
  unfold near at nearZ
  have far : 3*r < phi D A g f z := by
    apply Nat.lt_of_not_ge
    intro le
    apply ok
    refine Or.inr ⟨unp, fun _ u v hv => Nat.le_trans nearZ ?_⟩
    apply mono
    intro i hi h
    have rr := min u v hv
    exact ⟨fun e => close (by rw [← e];exact h),by omega⟩
  have rball := bestCrowd D A g hM unp hy
  have pos : allowed D A g f y := by
    refine Or.inr ⟨unp, fun _ u v hv => Nat.le_trans rball ?_⟩
    apply mono
    intro i hi h
    have rr := min u v hv
    exact ⟨h.1, by have := h.2;omega⟩
  have phiy : phi D A g f y ≤ r := by
    apply (phiSpec D A g hM _ _).2
    exact Nat.le_trans rball (mono (fun _ _ h => h.2))
  unfold ball at hy
  obtain ⟨i,hi,hz,h⟩ := hit (A:=A) (p:=fun i => D.d z (f.h i) ≤ phi D A g f z)
    (q:=fun i => f.h i = f.x ∨ D.d y (f.h i) ≤ r) (by omega)
  have yy := h.resolve_left (fun e => close (by rw [← e]; exact hz))
  have t := D.tri z (f.h i) y
  rw [D.sym (f.h i) y] at t
  exact ⟨y,pos,by omega⟩

def group (f k : F I X) (i : I) : Nat :=
  if k.h i = k.x then D.d (f.h i) (k.h i) else 0

theorem groupSum (f k : F I X) (dis : ∀ i ∈ A, f.h i = f.x → k.h i ≠ k.x) :
    total A (group D f k) + total A (group D k f) ≤ H D A f k := by
  induction A with
  | nil => simp [total,H,dist]
  | cons a t ih =>
    specialize ih (fun i hi => dis i (by simp [hi]))
    have le : group D f k a + group D k f a ≤ D.d (f.h a) (k.h a) := by
      have no := dis a (by simp)
      by_cases h : f.h a = f.x
      · unfold group
        rw [if_neg (no h), if_pos h, D.sym (k.h a) _]
        omega
      unfold group
      rw [if_neg h]
      split <;> omega
    simp only [total,H,dist,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem switchCount (f k : F I X) (a : good A g f) (b : good A g k)
    (dis : ∀ i ∈ A, f.l i = f.x → k.l i ≠ k.x) :
    A.length ≤ count A (fun i => f.h i = f.x ∨ k.h i = k.x) + 2*g := by
  let miss := fun i => ¬(k.l i = k.x ∨ k.h i = k.x)
  have t := disjoint (A:=A) (p:=miss) (q:=fun i => k.l i = k.x ∨ k.h i = k.x)
    (fun i _ h => h)
  have s : count A (fun i => f.l i = f.x ∨ f.h i = f.x) ≤
      count A (fun i => f.h i = f.x ∨ k.h i = k.x) + count A miss := by
    apply cover
    intro i hi hold
    rcases hold with hl|hh
    · by_cases kh : k.h i = k.x
      · exact Or.inl (Or.inr kh)
      exact Or.inr (fun h => dis i hi hl (h.resolve_right kh))
    exact Or.inl (Or.inl hh)
  unfold good at a b
  omega

theorem crossing (hM : 8*g < A.length) (f k : F I X) (a : good A g f) (b : good A g k)
    {z w : X} (az : allowed D A g f z) (aw : allowed D A g k w)
    (nz : z ≠ f.x) (nw : w ≠ k.x)
    (dis : ∀ i ∈ A, f.l i = f.x → k.l i ≠ k.x) :
    D.d z k.x ≤ 4 * total A (group D f k) := by
  have c := switchCount A g f k a b dis
  have u := (aw.resolve_left nw).1
  have big : many A g f := by
    have h := cover (A:=A) (p:=fun i => f.h i = f.x) (q:=fun i => k.h i = k.x)
      (r:=fun i => f.h i = f.x ∨ k.h i = k.x) (fun _ _ h => h)
    unfold pin crowd at u
    unfold many crowd
    omega
  let R := total A (group D f k)
  have yy : ∀ i ∈ A, k.h i = k.x → D.d k.x (f.h i) ≤ R := by
    intro i hi h
    have hp := part (group D f k) hi
    unfold group at hp
    rw [if_pos h, h, D.sym] at hp
    exact hp
  have valid : ball D A g f k.x R := by
    refine Nat.le_trans c (Nat.add_le_add_right ?_ _)
    apply mono
    intro i hi h
    exact Or.imp_right (yy i hi) h
  have cert := (az.resolve_left nz).2 big k.x R valid
  obtain ⟨i,hi,⟨ni,di⟩,h⟩ := hit (A:=A)
     (p:=fun i => f.h i ≠ f.x ∧ D.d z (f.h i) ≤ 3*R)
     (q:=fun i => f.h i = f.x ∨ k.h i = k.x) (by omega)
  have nearK := yy i hi (h.resolve_left ni)
  have t := D.tri z (f.h i) k.x
  rw [D.sym (f.h i) _] at t
  change D.d z k.x ≤ 4*R
  omega

abbrev Stage (I X : Type) := F I X × X
def edge (s t : Stage I X) :=
  L D A s.1 t.1 + 4 * H D A s.1 t.1 + D.d s.2 t.2

theorem edgeTri (s t u : Stage I X) :
    edge D A s u ≤ edge D A s t + edge D A t u := by
  have h := distTri D A s.1.h t.1.h u.1.h
  have l := distTri D A s.1.l t.1.l u.1.l
  have z := D.tri s.2 t.2 u.2
  unfold edge L H
  omega

def valid (s : Stage I X) := good A g s.1 ∧ allowed D A g s.1 s.2
def needs (s : Stage I X) := s.2 ≠ s.1.x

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
    omega
  by_cases hh : ∃ i ∈ A, f.h i = f.x ∧ k.h i = k.x
  · obtain ⟨i, hi, e, e'⟩ := hh
    have p : D.d (f.h i) (k.h i) ≤ H D A f k := part (fun j => D.d (f.h j) (k.h j)) hi
    rw [e,e'] at p
    omega
  have cs := crossing D A g hM f k a.1 b.1 a.2 b.2 ns nt
    (fun i hi hx hy => hl ⟨i,hi,hx,hy⟩)
  have ct := crossing D A g hM k f b.1 a.1 b.2 a.2 nt ns
    (fun i hi hy hx => hl ⟨i,hi,hx,hy⟩)
  have sum := groupSum D A f k (fun i hi hx hy => hh ⟨i,hi,hx,hy⟩)
  have t := D.tri f.x w k.x
  have u := D.tri w z k.x
  rw [D.sym f.x w] at t
  rw [D.sym w z] at u
  omega

def path (c : T → T → Nat) : List T → Nat
 | [] => 0
 | [_] => 0
 | x :: y :: t => c x y + path c (y :: t)

theorem path_map {U : Type} (c : U → U → Nat) (l : List T) (f : T → U) :
    path c (l.map f) = path (fun i j => c (f i) (f j)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact congrArg (fun k => c (f a) (f b) + k) ih

def heavyLen (s : List (Stage I X)) := path (fun x y => D.d x.2 y.2) s

theorem follow (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X) (z : X) (K : Nat)
    (reserve : ∀ k ∈ fs, pin A k → D.d z k.x ≤ K + H D A f k) :
    ∃ ws : List (Stage I X), ws.map Prod.fst = fs ∧
      (∀ w ∈ ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 5 * path (H D A) (f::fs) + K + 4 * phi D A g f z := by
  induction fs generalizing f z K with
  | nil => exact ⟨[], rfl, by simp, Nat.zero_le _⟩
  | cons k t ih =>
    have ex : ∃ y R, allowed D A g k y ∧
        (∀ p ∈ t, pin A p → D.d y p.x ≤ R + H D A k p) ∧
        D.d z y + R + 4 * phi D A g k y ≤ 5 * H D A f k + K + 4 * phi D A g f z := by
      by_cases b : pin A k
      · have big : many A g k := by unfold pin at b; unfold many; omega
        have rr := reserve k (by simp) b
        refine ⟨k.x, 0, Or.inl rfl, fun p _ pb => ?_, ?_⟩
        · simpa using pinsClose D A b pb
        rw [phiZero D A g hM k big]
        omega
      obtain ⟨y,hy,le⟩ := evict D A g hM k z b
      have drift := phiStep D A g hM f k z
      refine ⟨y, K + H D A f k + D.d z y, hy, ?_, by omega⟩
      intro p hp pb
      have rr := reserve p (by simp [hp]) pb
      have tr : H D A f p ≤ H D A f k + H D A k p := distTri D A _ _ _
      have u := D.tri y z p.x
      rw [D.sym y z] at u
      omega
    obtain ⟨y,R,hy,rs,pay⟩ := ex
    obtain ⟨ws,pr,va,len⟩ := ih k y R rs
    refine ⟨(k,y)::ws, by simp [pr], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w; exact hy
      exact va w h
    change D.d z y + heavyLen D ((k,y)::ws) ≤
      5 * (H D A f k + path (H D A) (k::t)) + K + 4*phi D A g f z
    omega

theorem flat (f k : F I X) (t : List (F I X)) (z : X) :
    heavyLen D ((f,z)::(k::t).map (fun a => (a,z))) = 0 := by
  induction t generalizing f k with
  | nil => exact Nat.add_eq_zero_iff.mpr ⟨D.refl z,rfl⟩
  | cons a t ih =>
     exact Nat.add_eq_zero_iff.mpr ⟨D.refl z, ih k a⟩

theorem heavy (hM : 8*g < A.length) (fs : List (F I X)) (f : F I X) :
    ∃ (z : X) (ws : List (Stage I X)), ws.map Prod.fst = fs ∧
      (∀ w ∈ (f,z)::ws, allowed D A g w.1 w.2) ∧
      heavyLen D ((f,z)::ws) ≤ 5 * path (H D A) (f::fs) ∧
      ((∃ p ∈ f::fs, many A g p) →
        heavyLen D ((f,z)::ws) + 2*phi D A g f z ≤ 5 * path (H D A) (f::fs)) := by
  induction fs generalizing f with
  | nil =>
    refine ⟨f.x,[], rfl, ?_, Nat.zero_le _, ?_⟩
    · intro w hw; simp at hw; subst w; exact Or.inl rfl
    intro b
    simp at b
    rw [phiZero D A g hM f b]
    exact Nat.le_refl 0
  | cons k t ih =>
    by_cases b : pin A f
    · have big : many A g f := by unfold pin at b;unfold many; omega
      obtain ⟨ws,pr,va,len⟩ := follow D A g hM (k::t) f f.x 0
        (fun p _ pb => by simpa using pinsClose D A b pb)
      rw [phiZero D A g hM f big] at len
      refine ⟨f.x, ws, pr, ?_, by omega, fun _ => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with e|h
        · subst w; exact Or.inl rfl
        exact va w h
      rw [phiZero D A g hM f big]
      omega
    by_cases has : ∃ p ∈ k::t, many A g p
    · obtain ⟨y,ws,pr,va,_,len⟩ := ih k
      specialize len has
      obtain ⟨z,hz,move⟩ := evict D A g hM f y b
      have drift := phiStep D A g hM k f y
      have sym : H D A k f = H D A f k := distSym D A _ _
      rw [D.sym y z] at move
      have pay : heavyLen D ((f,z)::(k,y)::ws) + 2*phi D A g f z ≤
          5*path (H D A) (f::k::t) := by
        change D.d z y + heavyLen D ((k,y)::ws) + 2*phi D A g f z ≤
          5*(H D A f k + path (H D A) (k::t))
        omega
      refine ⟨z,(k,y)::ws,by simp [pr],?_,by omega,fun _ => pay⟩
      intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w;exact hz
      exact va w h
    refine ⟨f.x,(k::t).map (fun p => (p,f.x)), by simp [Function.comp_def], ?_,
        by rw [flat];omega, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|h
      · subst w;exact Or.inl rfl
      obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      subst w
      have small : ¬ many A g p := fun m => has ⟨p,hp,m⟩
      have free : ¬ pin A p := by unfold pin;unfold many at small;omega
      exact Or.inr ⟨free,fun m => False.elim (small m)⟩
    intro any
    obtain ⟨p,hp,big⟩ := any
    rcases List.mem_cons.mp hp with e|h
    · subst p
      rw [flat,phiZero D A g hM f big]
      omega
    exact False.elim (has ⟨p,h,big⟩)

abbrev Row (I X : Type) := Stage I X × X
def served (r : Row I X) := r.2 = r.1.1.x ∨ r.1.2 = r.1.1.x
def lightLen (rs : List (Row I X)) := path (fun x y => D.d x.2 y.2) rs

theorem lightFlat (a : Stage I X) (t : List (Stage I X)) (z : X) :
    lightLen D ((a,z)::t.map (fun b => (b,z))) = 0 := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => exact Nat.add_eq_zero_iff.mpr ⟨D.refl z, ih b⟩

theorem light (hM : 8*g < A.length) (ts : List (Stage I X)) (s : Stage I X)
    (ok : ∀ w ∈ s::ts, valid D A g w) :
    ∃ (z : X) (rs : List (Row I X)), rs.map Prod.fst = ts ∧
      (∀ r ∈ (s,z)::rs, served r) ∧
      lightLen D ((s,z)::rs) ≤ path (edge D A) (s::ts) ∧
      ((∃ y ∈ s::ts, needs y) → ∀ q, valid D A g q → needs q →
        D.d q.1.x z + lightLen D ((s,z)::rs) ≤ edge D A q s + path (edge D A) (s::ts)) := by
  induction ts generalizing s with
  | nil =>
    refine ⟨s.1.x, [], rfl, ?_,Nat.zero_le _,?_⟩
    · intro r hr; simp at hr;subst r;exact Or.inl rfl
    intro any q v n
    simp at any
    exact Nat.add_le_add_right (lightCharge D A g hM q s v (ok s (by simp)) n any) 0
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
        exact Nat.add_le_add (lightCharge D A g hM q s v vs hq n) pay
      refine ⟨z,(t,z)::rs,by simp [pr],?_,?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with e|h
        · subst r;exact Or.inr (Classical.byContradiction n)
        exact va r h
      · change D.d z z + lightLen D ((t,z)::rs) ≤ edge D A s t + path (edge D A) (t::ts)
        rw [D.refl]
        omega
      intro _ q v hq
      specialize ext q v hq
      have tri := edgeTri D A q s t
      change D.d q.1.x z + (D.d z z + lightLen D ((t,z)::rs)) ≤
        edge D A q s + (edge D A s t + path (edge D A) (t::ts))
      rw [D.refl]
      omega
    refine ⟨s.1.x, (t::ts).map (fun r => (r,s.1.x)), by simp [Function.comp_def], ?_,
        by rw [lightFlat];omega,?_⟩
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
    omega

theorem edgeSplit (ss : List (Stage I X)) :
    path (edge D A) ss =
     path (L D A) (ss.map Prod.fst) + 4*path (H D A) (ss.map Prod.fst) + heavyLen D ss := by
  induction ss with
  | nil => rfl
  | cons s t ih =>
    cases t with
    | nil => rfl
    | cons k ts =>
      change (L D A s.1 k.1 + 4*H D A s.1 k.1 + D.d s.2 k.2) +
        path (edge D A) (k::ts) =
        (L D A s.1 k.1 + path (L D A) ((k::ts).map Prod.fst)) +
        4*(H D A s.1 k.1 + path (H D A) ((k::ts).map Prod.fst)) +
        (D.d s.2 k.2 + heavyLen D (k::ts))
      omega

theorem combine {w v l h u z : Nat} (price : w ≤ v)
    (lightCost : u ≤ l+4*h+z) (heavyCost : z ≤ 5*h) :
    w*u + v*z ≤ 14*(w*l + v*h) := by
  have wu := Nat.mul_le_mul_left w lightCost
  have vz := Nat.mul_le_mul_left v heavyCost
  have wh := Nat.mul_le_mul_right h price
  have wz := Nat.mul_le_mul_right z price
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm w 4] at wu
  rw [Nat.mul_left_comm v 5] at vz
  omega

-- Every family of walkers gives a free-start two-coordinate route.  Each
-- row stores ((the original input frame, new heavy), new light).
-- L and H sum the distances of all input walkers on each time step.
theorem weightedSplicing (w v : Nat) (price : w ≤ v) (hM : 8*g < A.length)
    (fs : List (F I X)) (ok : ∀ f ∈ fs, good A g f) :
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
      exact ⟨ok a.1 (by rw [← orig]; exact List.mem_map.mpr ⟨a,ha,rfl⟩),va a ha⟩
    obtain ⟨u,rs,p,serve,l,_⟩ := light D A g hM ss (f,z) validS
    have proj : (((f,z),u)::rs).map Prod.fst = (f,z)::ss := by simp [p]
    refine ⟨((f,z),u)::rs,by rw [proj,orig],serve,?_⟩
    rw [proj]
    rw [edgeSplit,orig] at l
    exact combine price l len

end
end WeightedSplice
#print axioms WeightedSplice.weightedSplicing
