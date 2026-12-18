import Std

/-!
The two covering arguments for weighted 3-server, on an arbitrary time type T.
A list is a finite family of trajectory IDs. An entry of f records the one
selected serving label of an ID at a request time. We use no bound on the
number of requests. The geometric hypotheses are restricted to their uses:
  * separated trajectories cannot share all three labels at common times;
  * a light conflict precludes any equal labels at its endpoints;
  * a heavy incompatibility precludes an equal heavy there.
The conversion of shared labels to metric costs is separate.
-/
namespace ServerCover

inductive Label where
  | L | H2 | H3
deriving DecidableEq, Repr
open Label

variable {I T : Type}

private theorem count_cover {s : List I} {p q r : I → Bool}
    (h : ∀ i ∈ s, p i → q i ∨ r i) :
    s.countP p ≤ s.countP q + s.countP r := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have h₀ := h a (by simp)
    have h₁ := ih (fun i hi => h i (by simp [hi]))
    simp only [List.countP_cons]
    by_cases hp : p a
    · rcases h₀ hp with hq | hr
      · simp only [hp, hq, ↓reduceIte]; omega
      · simp only [hp, hr, ↓reduceIte]; omega
    · simp [hp]; omega

private theorem list_cover {s : List I} {q r : I → Bool}
    (h : ∀ i ∈ s, q i ∨ r i) : s.length ≤ s.countP q + s.countP r := by
  have h' := count_cover (p := fun _ => true) (fun i hi _ => h i hi)
  simpa using h'

private theorem count_le {s : List I} {p q : I → Bool}
    (h : ∀ i ∈ s, p i → q i) : s.countP p ≤ s.countP q := by
  have h' := count_cover (q := q) (r := fun _ => false)
    (fun i hi hp => Or.inl (h i hi hp))
  simpa using h'

private theorem unique_bound {s : List I} {p : I → Bool} (nd : s.Nodup)
    (unique : ∀ i ∈ s, p i → ∀ j ∈ s, p j → i = j) : s.countP p ≤ 1 := by
  rw [List.countP_eq_length_filter]
  have nd' : (s.filter p).Nodup := List.filter_sublist.nodup nd
  have u : ∀ i ∈ s.filter p, ∀ j ∈ s.filter p, i = j := by
    simp only [List.mem_filter]
    exact fun i hi j hj => unique i hi.1 hi.2 j hj.1 hj.2
  generalize s.filter p = l at *
  match l with
  | [] => simp
  | [i] => simp
  | i :: j :: _ =>
    have e := u i (by simp) j (by simp)
    exact False.elim ((List.nodup_cons.mp nd').1 (by simp [e]))

/-- Strict majorities have an ID in common, including for lists of odd size. -/
theorem overlap {s : List I} {p q : I → Bool}
    (hp : s.length < 2 * s.countP p) (hq : s.length < 2 * s.countP q) :
    ∃ i ∈ s, p i ∧ q i := by
  apply Classical.byContradiction
  intro no
  have disj : ∀ i ∈ s, ¬ (p i ∧ q i) :=
    fun i hi h => no ⟨i,hi,h⟩
  have bd : s.countP p + s.countP q ≤ s.length := by
    clear hp hq no
    induction s with
    | nil => simp
    | cons i l ih =>
      have h₁ := ih (fun j hj => disj j (by simp [hj]))
      have h₀ := disj i (by simp)
      simp only [List.countP_cons, List.length_cons]
      by_cases h : p i
      · have hq' : ¬ q i := fun e => h₀ ⟨h,e⟩
        simp [h, hq']; omega
      · simp [h]; split <;> omega
  omega

def atLabel (f : I → T → Label) (t : T) (l : Label) (i : I) : Bool :=
  decide (f i t = l)

def pairAt (f : I → T → Label) (x y : T) (a b : Label) (i : I) : Bool :=
  decide (f i x = a ∧ f i y = b)

def tripleAt (f : I → T → Label) (x y z : T) (a b c : Label) (i : I) : Bool :=
  decide (f i x = a ∧ f i y = b ∧ f i z = c)

def Major (s : List I) (f : I → T → Label) (t : T) (a : Label) : Prop :=
  s.length < 2 * s.countP (atLabel f t a)

def Separated (s : List I) (f : I → T → Label) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∃ l, ∀ t, ¬ (f i t = l ∧ f j t = l)

def Conflict (s : List I) (f : I → T → Label) (x y : T) : Prop :=
  ∀ i ∈ s, f i x ≠ f i y

def NoSharedHeavy (s : List I) (f : I → T → Label) (x y : T) : Prop :=
  ∀ i ∈ s, f i x = f i y → f i x = L

def AllThree (a b c : Label) : Prop := ∀ l, l = a ∨ l = b ∨ l = c

private theorem all_three (a b c : Label) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : AllThree a b c := by
  intro l
  cases a <;> cases b <;> cases c <;> cases l <;> simp_all

variable {s : List I} {f : I → T → Label} {x y z u : T}

/-- Distinct trajectories cannot use the same permutation at three times. -/
theorem unique_permutation (nd : s.Nodup) (sep : Separated s f)
    (x y z : T) {a b c : Label} (abc : AllThree a b c) :
    s.countP (tripleAt f x y z a b c) ≤ 1 := by
  apply unique_bound nd
  simp only [tripleAt, decide_eq_true_eq]
  intro i hi ei j hj ej
  apply Classical.byContradiction
  intro ne
  obtain ⟨l,dis⟩ := sep i hi j hj ne
  rcases abc l with rfl | rfl | rfl
  · exact dis x ⟨ei.1, ej.1⟩
  · exact dis y ⟨ei.2.1, ej.2.1⟩
  · exact dis z ⟨ei.2.2, ej.2.2⟩

/-- If IDs agree on a switch, at most one can use the third label at any time. -/
theorem third_at_most_one (nd : s.Nodup) (sep : Separated s f)
    {a b c : Label} (abc : AllThree a b c)
    (agree : ∀ i ∈ s, f i x = a ∧ f i y = b) (t : T) :
    s.countP (atLabel f t c) ≤ 1 := by
  refine Nat.le_trans ?_ (unique_permutation nd sep x y t abc)
  apply count_le
  simp only [atLabel, tripleAt, decide_eq_true_eq]
  exact fun i hi e => ⟨(agree i hi).1,(agree i hi).2,e⟩

/-- If the first two times conflict and the third is incomparable with
both, the two heavy labels together occur at most four times at the third. -/
theorem heavy_bound (nd : s.Nodup) (sep : Separated s f)
    (xy : Conflict s f x y) (xz : NoSharedHeavy s f x z)
    (yz : NoSharedHeavy s f y z) (a b : Label)
    (ha : a ≠ L) (hb : b ≠ L) (ne : a ≠ b) :
    s.countP (atLabel f z a) ≤ 2 := by
  have lim := unique_permutation nd sep x y z
    (all_three L b a (Ne.symm hb) (Ne.symm ha) (Ne.symm ne))
  have lim' := unique_permutation nd sep x y z
    (all_three b L a hb (Ne.symm ne) (Ne.symm ha))
  have cov : s.countP (atLabel f z a) ≤
      s.countP (tripleAt f x y z L b a) + s.countP (tripleAt f x y z b L a) := by
    apply count_cover
    simp only [atLabel, tripleAt, decide_eq_true_eq]
    intro i hi ez
    have nx : f i x ≠ a := fun h => ha (h.symm.trans (xz i hi (h.trans ez.symm)))
    have ny : f i y ≠ a := fun h => ha (h.symm.trans (yz i hi (h.trans ez.symm)))
    have ax := all_three L b a (Ne.symm hb) (Ne.symm ha) (Ne.symm ne)
    rcases ax (f i x) with ex | ex | ex
    · rcases ax (f i y) with ey | ey | ey
      · exact False.elim (xy i hi (ex.trans ey.symm))
      · exact Or.inl ⟨ex,ey,ez⟩
      · exact False.elim (ny ey)
    · rcases ax (f i y) with ey | ey | ey
      · exact Or.inr ⟨ex,ey,ez⟩
      · exact False.elim (xy i hi (ex.trans ey.symm))
      · exact False.elim (ny ey)
    · exact False.elim (nx ex)
  omega

/-- A conflicting pair plus an incomparable conflict endpoint forces
nine trajectories with the same L-to-heavy switch. The conflict partner
u can equal x or y. The bound obtained here is 21, improving 23. -/
theorem outer_switch (nd : s.Nodup) (sep : Separated s f)
    (size : 21 ≤ s.length) (xy : Conflict s f x y)
    (xz : NoSharedHeavy s f x z) (yz : NoSharedHeavy s f y z)
    (zu : Conflict s f z u) :
    ∃ b, b ≠ L ∧ 9 ≤ s.countP (pairAt f z u L b) := by
  have h₂ := heavy_bound nd sep xy xz yz H2 H3 (by decide) (by decide) (by decide)
  have h₃ := heavy_bound nd sep xy xz yz H3 H2 (by decide) (by decide) (by decide)
  have cov : s.length ≤ s.countP (atLabel f z L) + s.countP (fun i => decide (f i z ≠ L)) := by
    apply list_cover
    simp only [atLabel, decide_eq_true_eq]
    intro i _
    exact Classical.em _
  have nonlight : s.countP (fun i => decide (f i z ≠ L)) ≤
      s.countP (atLabel f z H2) + s.countP (atLabel f z H3) := by
    apply count_cover
    simp only [atLabel, decide_eq_true_eq]
    intro i _ h
    cases e : f i z <;> simp_all
  have light : s.countP (atLabel f z L) ≤
      s.countP (pairAt f z u L H2) + s.countP (pairAt f z u L H3) := by
    apply count_cover
    simp only [pairAt, atLabel, decide_eq_true_eq]
    intro i hi e
    have hu := zu i hi
    rw [e] at hu
    cases v : f i u with
    | L => exact False.elim (hu v.symm)
    | H2 => exact Or.inl ⟨e,rfl⟩
    | H3 => exact Or.inr ⟨e,rfl⟩
  by_cases h : 9 ≤ s.countP (pairAt f z u L H2)
  · exact ⟨H2,by decide,h⟩
  · exact ⟨H3,by decide,by omega⟩


/-- Geometric separation of trajectories implies our label hypothesis.
The point at a given time is the same for all IDs that choose a given label. -/
theorem from_positions {P : Type} (pos : I → T → Label → P) (request : T → P)
    (serves : ∀ i ∈ s, ∀ t, pos i t (f i t) = request t)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ a, ∀ t, pos i t a ≠ pos j t a) :
    Separated s f := by
  intro i hi j hj ne
  obtain ⟨l,dis⟩ := apart i hi j hj ne
  refine ⟨l,?_⟩
  intro t same
  apply dis t
  rw [←same.1, serves i hi, same.1, ←same.2, serves j hj]

private theorem group_of_switch {a b : Label} (ne : a ≠ b)
    (nd : s.Nodup) (sep : Separated s f) {n : Nat}
    (many : n ≤ s.countP (pairAt f x y a b)) :
    ∃ (g : List I) (c : Label), g.Sublist s ∧ g.length = n ∧
      c ≠ a ∧ c ≠ b ∧ ∀ t, g.countP (atLabel f t c) ≤ 1 := by
  have third : ∃ c, c ≠ a ∧ c ≠ b := by
    cases a <;> cases b <;>
      first | exact ⟨L,by decide,by decide⟩
            | exact ⟨H2,by decide,by decide⟩
            | exact ⟨H3,by decide,by decide⟩
  obtain ⟨c,ca,cb⟩ := third
  let ids := s.filter (pairAt f x y a b)
  let g := ids.take n
  rw [List.countP_eq_length_filter] at many
  have sub : g.Sublist s := (List.take_sublist n ids).trans List.filter_sublist
  have grouped : ∀ i ∈ g, f i x = a ∧ f i y = b := by
    intro i hi
    have h := (List.mem_filter.mp ((List.take_sublist n ids).subset hi)).2
    simpa [pairAt] using h
  have sep' : Separated g f := fun i hi j hj => sep i (sub.subset hi) j (sub.subset hj)
  exact ⟨g,c,sub,List.length_take_of_le many,ca,cb,
    third_at_most_one (sub.nodup nd) sep' (all_three a b c ne ca.symm cb.symm) grouped⟩

/-- Contrapositive form used before reducing to width two. For the nine
distinct IDs in g, an actual miss after dropping c implies selection of c. -/
theorem outer_cover (nd : s.Nodup) (sep : Separated s f)
    (size : 21 ≤ s.length) :
    (∃ (g : List I) (c : Label), g.Sublist s ∧ g.length = 9 ∧
      c ≠ L ∧ ∀ t, g.countP (atLabel f t c) ≤ 1) ∨
    (∀ x y z u, Conflict s f x y → NoSharedHeavy s f x z →
      NoSharedHeavy s f y z → Conflict s f z u → False) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no x y z u xy xz yz zu
  obtain ⟨b,ne,h⟩ := outer_switch nd sep size xy xz yz zu
  obtain ⟨g,c,sub,n,cl,_,h'⟩ := group_of_switch ne.symm nd sep h
  exact no ⟨g,c,sub,n,cl,h'⟩

/-- Consecutive majority assignments have a common witnessing trajectory. -/
theorem majority_link {a : Label} (mx : Major s f x a) (my : Major s f y a) :
    ∃ i ∈ s, f i x = a ∧ f i y = a := by
  obtain ⟨i,hi,hx,hy⟩ := overlap mx my
  exact ⟨i,hi,of_decide_eq_true hx,of_decide_eq_true hy⟩

/- The side function is L on points outside both sides, H2 on side two,
and H3 on side three. Only a light or that side's heavy can serve. -/
def Legal (s : List I) (f : I → T → Label) (side : T → Label) : Prop :=
  ∀ i ∈ s, ∀ t, f i t = L ∨ f i t = side t

variable {side : T → Label}

/-- Three trajectories on disjoint sides with one separated label leave
a majority on one of the other labels at every request. -/
theorem retained_majority (n : s.length = 3) (legal : Legal s f side)
    {c : Label} (dis : ∀ t, s.countP (atLabel f t c) ≤ 1) (t : T) :
    ∃ a, a ≠ c ∧ Major s f t a := by
  have h : s.length ≤ s.countP (atLabel f t L) + s.countP (atLabel f t (side t)) := by
    apply list_cover
    simp only [atLabel, decide_eq_true_eq]
    exact fun i hi => legal i hi t
  have witness : ∃ a, Major s f t a := by
    by_cases m : Major s f t L
    · exact ⟨L,m⟩
    · exact ⟨side t, by unfold Major at *; omega⟩
  obtain ⟨a,ma⟩ := witness
  refine ⟨a,?_,ma⟩
  intro e
  subst a
  have := dis t
  unfold Major at ma
  omega

def SmallSwitches (s : List I) (f : I → T → Label) : Prop :=
  ∀ x y a b, a ≠ b → s.countP (pairAt f x y a b) ≤ 2

/-- With no triple agreeing on a switch, at each conflict endpoint all
users of L have the same heavy at the opposite endpoint, and are at most two. -/
theorem side_light_bound (legal : Legal s f side) (small : SmallSwitches s f)
    (xy : Conflict s f x y) : s.countP (atLabel f x L) ≤ 2 := by
  have h : ∀ i ∈ s, f i x = L → f i y = side y ∧ L ≠ side y := by
    intro i hi ei
    have ne : L ≠ f i y := ei ▸ xy i hi
    rcases legal i hi y with e | e
    · exact False.elim (ne e.symm)
    · exact ⟨e,e ▸ ne⟩
  by_cases good : L ≠ side y
  · refine Nat.le_trans ?_ (small x y L (side y) good)
    apply count_le
    simp only [atLabel, pairAt, decide_eq_true_eq]
    exact fun i hi e => ⟨e,(h i hi e).1⟩
  · have empty : s.countP (atLabel f x L) = 0 := by
      rw [List.countP_eq_zero]
      exact fun i hi e => good (h i hi (of_decide_eq_true e)).2
    omega

theorem heavy_majority (n : 5 ≤ s.length) (legal : Legal s f side)
    (small : SmallSwitches s f) (xy : Conflict s f x y) :
    side x ≠ L ∧ Major s f x (side x) := by
  have h := side_light_bound legal small xy
  have both : s.length ≤ s.countP (atLabel f x L) + s.countP (atLabel f x (side x)) := by
    apply list_cover
    simp only [atLabel, decide_eq_true_eq]
    exact fun i hi => legal i hi x
  constructor
  · intro e; rw [e] at both; omega
  · unfold Major; omega

/-- Both endpoints have different non-light majorities. -/
theorem cross_sides (n : 5 ≤ s.length) (legal : Legal s f side)
    (small : SmallSwitches s f) (xy : Conflict s f x y) :
    (side x = H2 ∧ side y = H3) ∨ (side x = H3 ∧ side y = H2) := by
  have yx : Conflict s f y x := fun i hi => Ne.symm (xy i hi)
  obtain ⟨nx,mx⟩ := heavy_majority n legal small xy
  obtain ⟨ny,my⟩ := heavy_majority n legal small yx
  have ne : side x ≠ side y := by
    intro e
    rw [e] at mx
    obtain ⟨i,hi,ex,ey⟩ := majority_link mx my
    exact xy i hi (ex.trans ey.symm)
  cases ex : side x <;> cases ey : side y <;> simp_all

/-- Full combinatorial dichotomy. Either three IDs admit majority assignments
on the same retained pair or all conflicts are hit by assigning H2 at a
subset of side two where it has strict majority. The predicate P is that
subset. The complementary L times have no conflict. -/
theorem side_cover (nd : s.Nodup) (sep : Separated s f)
    (n : 5 ≤ s.length) (legal : Legal s f side) :
    (∃ (g : List I) (c : Label), g.Sublist s ∧ g.length = 3 ∧
      ∀ t, ∃ a, a ≠ c ∧ Major g f t a) ∨
    (∃ P : T → Prop, (∀ t, P t → side t = H2 ∧ Major s f t H2) ∧
      ∀ x y, Conflict s f x y → P x ∨ P y) := by
  by_cases small : SmallSwitches s f
  · right
    refine ⟨fun t => side t = H2 ∧ Major s f t H2,fun _ h => h,?_⟩
    intro x y xy
    rcases cross_sides n legal small xy with h | h
    · have m := (heavy_majority n legal small xy).2
      rw [h.1] at m
      exact Or.inl ⟨h.1,m⟩
    · have yx : Conflict s f y x := fun i hi => Ne.symm (xy i hi)
      have m := (heavy_majority n legal small yx).2
      rw [h.2] at m
      exact Or.inr ⟨h.2,m⟩
  · left
    apply Classical.byContradiction
    intro none
    apply small
    intro x y a b ne
    apply Nat.le_of_not_lt
    intro many
    obtain ⟨g,c,sub,n',_,_,dis⟩ := group_of_switch ne nd sep many
    have ok : Legal g f side := fun i hi => legal i (sub.subset hi)
    exact none ⟨g,c,sub,n',retained_majority n' ok dis⟩


/-- An assignment to two different labels with all links witnessed. A light
link may use the movement of any heavier label of the witness. -/
theorem assign_pair (nd : s.Nodup) (sep : Separated s f)
    (n : 5 ≤ s.length) (legal : Legal s f side) :
    ∃ (a b : Label) (A : T → Label), a ≠ b ∧
      (∀ t, A t = a ∨ A t = b) ∧
      (∀ t, A t = L ∨ A t = side t) ∧
      ∀ x y, A x = A y → ∃ i ∈ s, f i x = f i y ∧ (A x = L ∨ A x = f i x) := by
  classical
  rcases side_cover nd sep n legal with ⟨g,c,sub,_,maj⟩ | ⟨P,m,hit⟩
  · obtain ⟨A,hA⟩ := Classical.skolem.mp maj
    have two : ∃ a b, a ≠ b ∧ ∀ l, l ≠ c → l = a ∨ l = b := by
      cases c with
      | L => exact ⟨H2,H3,by decide, by intro l; cases l <;> simp⟩
      | H2 => exact ⟨L,H3,by decide, by intro l; cases l <;> simp⟩
      | H3 => exact ⟨L,H2,by decide, by intro l; cases l <;> simp⟩
    obtain ⟨a,b,ne,choice⟩ := two
    refine ⟨a,b,A,ne,fun t => choice _ (hA t).1,?_,?_⟩
    · intro t
      obtain ⟨i,hi,e,_⟩ := majority_link (hA t).2 (hA t).2
      rw [←e]
      exact legal i (sub.subset hi) t
    · intro x y eq
      have my := (hA y).2
      rw [←eq] at my
      obtain ⟨i,hi,ex,ey⟩ := majority_link (hA x).2 my
      exact ⟨i,sub.subset hi,ex.trans ey.symm,Or.inr ex.symm⟩
  · let A : T → Label := fun t => if P t then H2 else L
    refine ⟨H2,L,A,by decide,?_,?_,?_⟩
    · intro t; unfold A; split <;> simp
    · intro t; unfold A; split
      · next h => exact Or.inr (m t h).1.symm
      · exact Or.inl rfl
    · intro x y eq
      by_cases px : P x
      · have py : P y := by
          by_cases hy : P y
          · exact hy
          · simp [A,px,hy] at eq
        obtain ⟨i,hi,ex,ey⟩ := majority_link (m x px).2 (m y py).2
        exact ⟨i,hi,ex.trans ey.symm,Or.inr (by simpa [A,px] using ex.symm)⟩
      · have py : ¬ P y := by intro hy; simp [A,px,hy] at eq
        apply Classical.byContradiction
        intro none
        have xy : Conflict s f x y := fun i hi e =>
          none ⟨i,hi,e,Or.inl (by simp [A,px])⟩
        exact (hit x y xy).elim px py

/-! A finite-path model for the entire disjoint-side splicing inequality.
The distance for a coordinate already incorporates its weight. The cost type
can be any nonnegative ordered additive commutative monoid. -/
namespace Travel

class Cost (C : Type) extends Add C, LE C, Zero C where
  refl : ∀ a : C, a ≤ a
  trans : ∀ {a b c : C}, a ≤ b → b ≤ c → a ≤ c
  nonneg : ∀ a : C, 0 ≤ a
  zeroAdd : ∀ a : C, 0 + a = a
  comm : ∀ a b : C, a + b = b + a
  assoc : ∀ a b c : C, a + b + c = a + (b + c)
  plus : ∀ {a b c d : C}, a ≤ b → c ≤ d → a + c ≤ b + d

open Cost
variable {C X : Type} [Cost C]
instance : Std.Commutative (α := C) (· + ·) := ⟨comm⟩
instance : Std.Associative (α := C) (· + ·) := ⟨assoc⟩
instance : Trans (α := C) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Cost.trans⟩
private theorem more (a b : C) : a ≤ a+b := by
  have h := plus (refl a) (nonneg b)
  rwa [comm a 0,zeroAdd] at h
private theorem more' (a b : C) : b ≤ a+b := by rw [comm]; exact more _ _
private theorem equalLe {a b : C} (e : a = b) : a ≤ b := e ▸ refl _

structure Metric (X C : Type) [Cost C] where
  d : X → X → C
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable (m : Metric X C)

def len : List X → C
  | [] => 0
  | [_] => 0
  | x :: y :: zs => m.d x y + len (y :: zs)

private theorem shortAfter (x : X) {xs ys : List X} (sub : xs.Sublist ys) :
    len m (x :: xs) ≤ len m (x :: ys) := by
  induction sub generalizing x with
  | slnil => exact refl _
  | @cons l r y _ ih =>
    apply Cost.trans (ih x)
    cases r with
    | nil => exact nonneg _
    | cons z zs =>
      simp only [len]
      rw [← assoc]
      exact plus (m.tri _ _ _) (refl _)
  | cons₂ y _ ih => exact plus (refl _) (ih y)

theorem shortcut {xs ys : List X} (sub : xs.Sublist ys) :
    len m xs ≤ len m ys := by
  induction sub with
  | slnil => exact refl _
  | @cons l r y _ ih =>
    apply Cost.trans ih
    cases r with
    | nil => exact nonneg _
    | cons z zs => exact more' _ _
  | cons₂ y h _ => exact shortAfter m y h

private theorem final_leg (p : T → X) (ts : List T) (t : T) (h : t ∈ ts) (z : X) :
    m.d (p t) z ≤ len m (ts.map p ++ [z]) := by
  have inside : p t ∈ ts.map p := List.mem_map.mpr ⟨t,h,rfl⟩
  have q := shortcut m ((List.singleton_sublist.mpr inside).append_right [z])
  simpa [len, show ∀ a : C, a + 0 = a from fun a => by rw [comm,zeroAdd]] using q

def total (s : List I) (k : I → C) := (s.map k).foldr (· + ·) 0

private theorem part {i : I} (hi : i ∈ s) (k : I → C) :
    k i ≤ total s k := by
  induction s with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact more _ _
    · exact Cost.trans (ih h) (more' _ _)

private theorem sumLe {p q : I → C} (s : List I) (le : ∀ i, p i ≤ q i) :
    total s p ≤ total s q := by
  induction s with
  | nil => exact refl _
  | cons i _ ih => exact plus (le i) ih

private theorem sumAdd (s : List I) (p q : I → C) :
    total s (fun i => p i + q i) = total s p + total s q := by
  induction s with
  | nil => simp [total,zeroAdd]
  | cons i l ih =>
    change (p i + q i) + total l (fun i => p i + q i) =
      (p i + total l p) + (q i + total l q)
    rw [ih]
    ac_rfl

def labels : List Label := [L,H2,H3]
private theorem member (a : Label) : a ∈ labels := by cases a <;> simp [labels]

variable (d : Label → Metric X C) (p : I → T → Label → X)
    (e : I → Label → X) (ts : List T)

def price (i : I) : C :=
  total labels (fun a => len (d a) (ts.map (fun t => p i t a) ++ [e i a]))

def apartCost (i j : I) : C := total labels (fun a => (d a).d (e i a) (e j a))

/-- Pairwise endpoint inequalities imply separation with no prior
assumption on how often coordinates were assigned requests. -/
theorem separation (all : ∀ t, t ∈ ts)
    (far : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
       ¬ apartCost d e i j ≤ price d p e ts i + price d p e ts j)
    (request : T → X) (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = request t) :
    Separated s f := by
  refine from_positions p request serves ?_
  intro i hi j hj ne
  apply Classical.byContradiction
  intro no
  apply far i hi j hj ne
  unfold price apartCost
  rw [←sumAdd]
  apply sumLe
  intro a
  have some : ∃ t, p i t a = p j t a := by
    apply Classical.byContradiction
    exact fun none => no ⟨a,fun t eq => none ⟨t,eq⟩⟩
  obtain ⟨t,hit⟩ := some
  apply Cost.trans ((d a).tri _ (p i t a) _)
  apply plus
  · rw [(d a).sym]
    exact final_leg (d a) (fun t => p i t a) ts t (all t) _
  · rw [hit]
    exact final_leg (d a) (fun t => p j t a) ts t (all t) _

def travel (s : List I) (xs : List T) : C :=
  total s (fun i => total labels (fun a => len (d a) (xs.map (fun t => p i t a))))

def step (s : List I) (x y : T) : C :=
  total s (fun i => total labels (fun a => (d a).d (p i x a) (p i y a)))

private theorem travel_cons (s : List I) (x y : T) (zs : List T) :
    travel d p s (x :: y :: zs) = step d p s x y + travel d p s (y :: zs) := by
  unfold travel step
  rw [←sumAdd]
  apply congrArg (total s)
  funext i
  rw [←sumAdd]
  rfl

private theorem pay (request : T → X) (a : Label) (xs : List T)
    (link : ∀ x ∈ xs, ∀ y ∈ xs, (d a).d (request x) (request y) ≤ step d p s x y) :
    len (d a) (xs.map request) ≤ travel d p s xs := by
  induction xs with
  | nil => exact nonneg _
  | cons x ys ih =>
    cases ys with
    | nil => exact nonneg _
    | cons y zs =>
      rw [travel_cons]
      exact plus (link x (by simp) y (by simp))
        (ih (fun u hu v hv => link u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)))

private theorem travel_bound (s : List I) {xs : List T} (sub : xs.Sublist ts) :
    travel d p s xs ≤ total s (price d p e ts) := by
  apply sumLe
  intro i
  apply sumLe
  intro a
  exact shortcut (d a) (List.sublist_append_of_sublist_left (sub.map _))


/-- The free-start cost of one coordinate on its assigned requests. -/
def assigned (r : T → X) (A : T → Label) (a : Label) : C :=
  len (d a) ((ts.filter (fun t => decide (A t = a))).map r)

/-- Side splicing for arbitrary weighted distances. Take optimal free-start
paths as input in the manuscript. The pairwise endpoint hypothesis uses their
actual costs inclusive of terminal moves. The output assignment gives a legal
fixed pair and its free-start cost on all requests, bounded by twice the
total cost of the paths. Here T comprises only actual request times. -/
theorem side_splice (request : T → X)
    (light : ∀ a x y, (d L).d x y ≤ (d a).d x y)
    (all : ∀ t, t ∈ ts) (nd : s.Nodup) (n : 5 ≤ s.length)
    (legal : Legal s f side) (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = request t)
    (far : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬ apartCost d e i j ≤ price d p e ts i + price d p e ts j) :
    ∃ (a b : Label) (A : T → Label), a ≠ b ∧
      (∀ t, A t = a ∨ A t = b) ∧ (∀ t, A t = L ∨ A t = side t) ∧
      assigned d ts request A a + assigned d ts request A b ≤
         total s (price d p e ts) + total s (price d p e ts) := by
  have sep := separation d p e ts all far request serves
  obtain ⟨a,b,A,ne,two,ok,matchLink⟩ := assign_pair nd sep n legal
  refine ⟨a,b,A,ne,two,ok,?_⟩
  have charge : ∀ l, assigned d ts request A l ≤ total s (price d p e ts) := by
    intro l
    unfold assigned
    refine Cost.trans ?_ (travel_bound d p e ts s (List.filter_sublist (p := fun t => decide (A t = l))))
    apply pay
    intro x hx y hy
    have ax : A x = l := of_decide_eq_true (List.mem_filter.mp hx).2
    have ay : A y = l := of_decide_eq_true (List.mem_filter.mp hy).2
    obtain ⟨i,hi,equal,weight⟩ := matchLink x y (ax.trans ay.symm)
    unfold step
    apply Cost.trans _ (part hi _)
    apply Cost.trans _ (part (member (f i x)) _)
    have ry : p i y (f i x) = request y := by rw [equal,serves i hi]
    rw [serves i hi,ry,←ax]
    rcases weight with h | h
    · rw [h]; exact light _ _ _
    · rw [h]; exact refl _
  exact plus (charge a) (charge b)
end Travel
end ServerCover
