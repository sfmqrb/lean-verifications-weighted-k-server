import Cover

/-!
Lemma 6.4, with the manuscript's conflict endpoints and its separate
bounds for the two branches. For a contiguous interval [x,y] we charge
the actual sum of the input movements along that interval. A link is
cheap when its cost fits every such occurrence in the finite time list.
The application uses distinct request times, in chronological order.
-/

namespace ServerCover.Travel.SideExact
open Label Cost
variable {T X I C : Type} [Cost C]

private theorem mono {s : List I} {f g : I → C} (h : ∀ i, f i ≤ g i) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact refl _
  | cons i _ ih => exact plus (h i) ih

private theorem sum_plus (s : List I) (f g : I → C) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [total, zeroAdd]
  | cons i is ih =>
    change f i + g i + total is (fun j => f j + g j) =
      f i + total is f + (g i + total is g)
    rw [ih]
    ac_rfl

private theorem exchange (s : List I) (l : List T) (g : I → T → C) :
    total s (fun i => total l (g i)) = total l (fun t => total s (fun i => g i t)) := by
  induction s with
  | nil =>
    show 0 = total l (fun _ => 0)
    induction l with
    | nil => rfl
    | cons x l ih =>
      change 0 = 0 + total l (fun _ => 0)
      rw [zeroAdd]; exact ih
  | cons i is ih =>
    change total l (g i) + total is (fun j => total l (g j)) =
      total l (fun t => g i t + total is (fun j => g j t))
    rw [ih,sum_plus]

private theorem more (a b : C) : a ≤ a+b := by
  have h := plus (refl a) (nonneg b)
  rwa [comm a 0,zeroAdd] at h

private theorem part {s : List I} {i : I} (hi : i ∈ s) (g : I → C) :
    g i ≤ total s g := by
  induction s with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl|h
    · exact more _ _
    · change g i ≤ g j + total js g
      rw [comm]
      exact Cost.trans (ih h) (more _ _)

private theorem two_parts {a b : I} {s : List I} (ne : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (g : I → C) : g a + g b ≤ total s g := by
  induction s with
  | nil => simp at ha
  | cons i is ih =>
    change g a + g b ≤ g i + total is g
    rcases List.mem_cons.mp ha with rfl|h
    · exact plus (refl _) (part ((List.mem_cons.mp hb).resolve_left ne.symm) _)
    rcases List.mem_cons.mp hb with rfl|k
    · rw [comm (g a)]
      exact plus (refl _) (part h _)
    rw [comm (g i)]
    exact Cost.trans (ih h k) (more _ _)

private theorem len_join (m : Metric X C) (xs : List X) (y : X) (ys : List X) :
    len m (xs ++ y::ys) = len m (xs ++ [y]) + len m (y::ys) := by
  induction xs with
  | nil => simp [len,zeroAdd]
  | cons x xs ih =>
    cases xs with
    | nil => simp [len,assoc,zeroAdd]
    | cons z zs =>
      change m.d x z + len m ((z::zs) ++ y::ys) =
        m.d x z + len m ((z::zs) ++ [y]) + _
      rw [ih,assoc]

def Additive (clock : List T → C) :=
  ∀ (xs : List T) (y : T) (ys : List T),
    clock (xs ++ y::ys) = clock (xs ++ [y]) + clock (y::ys)

private theorem sum_additive {g : I → List T → C} (s : List I)
    (h : ∀ i, Additive (g i)) : Additive (fun xs => total s (fun i => g i xs)) := by
  intro xs y ys
  simp only [h _ xs y ys, sum_plus]

/-- An ordered link uses the input movement from x to y, endpoints included. -/
def Cheap (clock : List T → C) (ts : List T) (r : T → X) (m : Metric X C) (x y : T) :=
  ∀ before mid after : List T, ts = before ++ x::(mid ++ y::after) →
    m.d (r x) (r y) ≤ clock (x::(mid ++ [y]))

private theorem pay {clock : List T → C} (add : Additive clock) (ts : List T)
    (r : T → X) (m : Metric X C) (P : T → Bool)
    (ok : ∀ x y, P x → P y → Cheap clock ts r m x y) :
    len m ((ts.filter P).map r) ≤ clock ts := by
  have fromMark (xs : List T) (x : T) (before mid : List T)
      (eq : ts = before ++ x::(mid ++ xs)) (hx : P x) :
      len m (r x :: (xs.filter P).map r) ≤ clock (x::(mid ++ xs)) := by
    induction xs generalizing x before mid with
    | nil => exact nonneg _
    | cons y ys ih =>
      by_cases hy : P y
      · rw [List.filter_cons_of_pos hy,List.map_cons,len,← List.cons_append,add]
        refine plus (ok x y hx hy before mid ys eq) (ih y (before ++ x::mid) [] ?_ hy)
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq
      · rw [List.filter_cons_of_neg hy]
        simpa only [List.append_assoc,List.singleton_append] using
          ih x before (mid ++ [y]) (by simpa only [List.append_assoc,List.singleton_append] using eq) hx
  have start (xs before : List T) (eq : ts = before ++ xs) :
      len m ((xs.filter P).map r) ≤ clock xs := by
    induction xs generalizing before with
    | nil => exact nonneg _
    | cons x xs ih =>
      by_cases hx : P x
      · rw [List.filter_cons_of_pos hx,List.map_cons]
        exact fromMark xs x before [] eq hx
      · rw [List.filter_cons_of_neg hx]
        have h := ih (before ++ [x]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
        cases xs with
        | nil => exact nonneg _
        | cons y ys =>
          rw [show x::y::ys = [x] ++ y::ys from rfl,add,comm]
          exact Cost.trans h (more _ _)
  exact start ts [] rfl

variable (d : Label → Metric X C) (p : I → T → Label → X) (s : List I)

/-- Movement in one named coordinate across the input solutions. -/
def coordinate (a : Label) (xs : List T) :=
  total s (fun i => len (d a) (xs.map (fun x => p i x a)))

theorem travel_eq (xs : List T) :
    travel d p s xs = total labels (fun a => coordinate d p s a xs) :=
  exchange s labels (fun i a => len (d a) (xs.map (fun x => p i x a)))

private theorem coordinate_add (a : Label) : Additive (coordinate d p s a) := by
  apply sum_additive s
  intro i xs y ys
  simp only [List.map_append,List.map_cons,List.map_nil]
  exact len_join _ _ _ _

private theorem travel_add : Additive (travel d p s) := by
  have eq : travel d p s = fun xs => total labels (fun a => coordinate d p s a xs) :=
    funext (travel_eq d p s)
  rw [eq]
  exact sum_additive labels (coordinate_add d p s)

private theorem member (a : Label) : a ∈ labels := by cases a <;> simp [labels]

private theorem component_le (a : Label) (xs : List T) :
    coordinate d p s a xs ≤ travel d p s xs := by
  rw [travel_eq]
  exact part (member a) (fun l => coordinate d p s l xs)

private theorem travel_le (e : I → Label → X) (ts : List T) :
    travel d p s ts ≤ total s (price d p e ts) := by
  apply mono
  intro i
  apply mono
  intro a
  exact shortcut (d a) (List.sublist_append_of_sublist_left (List.Sublist.refl _))

variable (ts : List T) (r : T → X) {s : List I} {side : T → Label} {f : I → T → Label}

private theorem witnessed (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t)
    {a : Label} {x y : T} {i : I} (hi : i ∈ s) (hx : f i x = a) (hy : f i y = a) :
    Cheap (coordinate d p s a) ts r (d a) x y := by
  intro before mid after _
  have ex : p i x a = r x := hx ▸ serves i hi x
  have ey : p i y a = r y := hy ▸ serves i hi y
  apply Cost.trans _ (part hi (fun j => len (d a)
    ((x::(mid ++ [y])).map (fun t => p j t a))))
  have sub : [x,y].Sublist (x::(mid ++ [y])) :=
    List.Sublist.cons₂ x (List.sublist_append_of_sublist_right (List.Sublist.refl _))
  have h := shortcut (d a) (sub.map (fun t => p i t a))
  simpa only [List.map_cons,List.map_nil,len,ex,ey,
    show ∀ z : C, z + 0 = z from fun z => by rw [comm,zeroAdd]] using h

private theorem majority_price (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t)
    (A : T → Label) (a : Label) {g : List I} (sub : g.Sublist s)
    (maj : ∀ t, A t = a → Major g f t a) :
    assigned d ts r A a ≤ coordinate d p s a ts := by
  apply pay (coordinate_add d p s a)
  intro x y hx hy
  obtain ⟨i,hi,ex,ey⟩ := majority_link (maj x (of_decide_eq_true hx)) (maj y (of_decide_eq_true hy))
  exact witnessed d p ts r serves (sub.subset hi) ex ey

/-- A conflict in either time direction. This is defined solely by
the metric and the trajectories, independently of the serving labels. -/
def clash (s : List I) (x y : T) :=
  ¬Cheap (travel d p s) ts r (d L) x y ∨ ¬Cheap (travel d p s) ts r (d L) y x

private theorem clash_labels (light : ∀ a x y, (d L).d x y ≤ (d a).d x y)
    (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t)
    {x y : T} (h : clash d p ts r s x y) : Conflict s f x y := by
  intro i hi e
  have cheap {u v : T} (same : f i u = f i v) :
      Cheap (travel d p s) ts r (d L) u v := by
    intro before mid after eq
    have h' := witnessed d p ts r serves hi rfl same.symm before mid after eq
    exact Cost.trans (light (f i u) _ _) (Cost.trans h' (component_le d p s _ _))
  exact h.elim (fun no => no (cheap e)) (fun no => no (cheap e.symm))

private theorem all_of_ne (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    AllThree a b c := by
  intro l
  cases a <;> cases b <;> cases c <;> cases l <;> simp_all

/-- Three trajectories with a common switch leave only two majority labels. -/
private theorem triple (nd : s.Nodup) (sep : Separated s f) (legal : Legal s f side)
    (large : ¬SmallSwitches s f) :
    ∃ (a b : Label) (g : List I) (A : T → Label), a ≠ b ∧ g.Sublist s ∧ g.length = 3 ∧
      (∀ t, A t = a ∨ A t = b) ∧ (∀ t, A t = L ∨ A t = side t) ∧
      ∀ t, Major g f t (A t) := by
  classical
  apply Classical.byContradiction
  intro none
  apply large
  intro x y a b ne
  apply Nat.le_of_not_lt
  intro many
  let ids := s.filter (pairAt f x y a b)
  let g := ids.take 3
  rw [List.countP_eq_length_filter] at many
  have sub : g.Sublist s := (List.take_sublist 3 ids).trans List.filter_sublist
  have n : g.length = 3 := List.length_take_of_le many
  have agree : ∀ i ∈ g, f i x = a ∧ f i y = b := by
    intro i hi
    have h := (List.mem_filter.mp ((List.take_sublist 3 ids).subset hi)).2
    simpa [pairAt] using h
  obtain ⟨c,all⟩ : ∃ c, AllThree a b c := by
    cases a <;> cases b <;> first
      | contradiction
      | exact ⟨L,all_of_ne _ _ _ ne (by decide) (by decide)⟩
      | exact ⟨H2,all_of_ne _ _ _ ne (by decide) (by decide)⟩
      | exact ⟨H3,all_of_ne _ _ _ ne (by decide) (by decide)⟩
  have sep' : Separated g f := fun i hi j hj => sep i (sub.subset hi) j (sub.subset hj)
  have ok : Legal g f side := fun i hi => legal i (sub.subset hi)
  have dis := third_at_most_one (sub.nodup nd) sep' all agree
  obtain ⟨A,hA⟩ := Classical.skolem.mp (retained_majority n ok dis)
  apply none
  refine ⟨a,b,g,A,ne,sub,n,?_,?_,fun t => (hA t).2⟩
  · intro t
    rcases all (A t) with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim ((hA t).1 e)
  · intro t
    obtain ⟨i,hi,eq,_⟩ := majority_link (hA t).2 (hA t).2
    rw [← eq]
    exact ok i hi t

/-- In the common-switch case the two coordinates together cost at most D. -/
theorem switch_price (nd : s.Nodup) (sep : Separated s f) (legal : Legal s f side)
    (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t) (large : ¬SmallSwitches s f) :
    ∃ (a b : Label) (A : T → Label), a ≠ b ∧
      (∀ t, A t = a ∨ A t = b) ∧ (∀ t, A t = L ∨ A t = side t) ∧
      assigned d ts r A a + assigned d ts r A b ≤ travel d p s ts := by
  obtain ⟨a,b,g,A,ne,sub,_,two,ok,maj⟩ := triple nd sep legal large
  refine ⟨a,b,A,ne,two,ok,?_⟩
  have paid (l : Label) : assigned d ts r A l ≤ coordinate d p s l ts :=
    majority_price d p ts r serves A l sub (fun t h => h ▸ maj t)
  rw [travel_eq]
  exact Cost.trans (plus (paid a) (paid b))
    (two_parts ne (member a) (member b) (fun l => coordinate d p s l ts))

/-- Assign H2 precisely the side-two endpoints of actual metric conflicts. -/
noncomputable def by_endpoint (s : List I) (side : T → Label) (x : T) : Label := by
  classical
  exact if side x = H2 ∧ ∃ y, clash d p ts r s x y then H2 else L

/-- In the absence of a common switch, H2 pays from its own coordinate
and the light server pays from the full input movement. -/
theorem endpoint_price (light : ∀ a x y, (d L).d x y ≤ (d a).d x y)
    (n : 5 ≤ s.length) (legal : Legal s f side)
    (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t) (small : SmallSwitches s f) :
    let A := by_endpoint d p ts r s side
    (∀ t, A t = H2 ∨ A t = L) ∧ (∀ t, A t = L ∨ A t = side t) ∧
    assigned d ts r A H2 ≤ coordinate d p s H2 ts ∧
    assigned d ts r A L ≤ travel d p s ts := by
  classical
  let A := by_endpoint d p ts r s side
  have iff (t : T) : A t = H2 ↔ side t = H2 ∧ ∃ y, clash d p ts r s t y := by
    simp [A,by_endpoint]
  have two (t : T) : A t = H2 ∨ A t = L := by
    unfold A by_endpoint
    split <;> simp
  refine ⟨two,?_,?_,?_⟩
  · intro t
    rcases two t with e|e
    · exact Or.inr (e.trans ((iff t).mp e).1.symm)
    · exact Or.inl e
  · refine majority_price d p ts r serves A H2 (List.Sublist.refl _) ?_
    intro t h
    obtain ⟨eq,y,bad⟩ := (iff t).mp h
    have maj := (heavy_majority n legal small (clash_labels d p ts r light serves bad)).2
    rwa [eq] at maj
  · apply pay (travel_add d p s)
    intro x y hx hy
    have ex : A x = L := of_decide_eq_true hx
    have ey : A y = L := of_decide_eq_true hy
    apply Classical.byContradiction
    intro no
    have xy : clash d p ts r s x y := Or.inl no
    rcases cross_sides n legal small (clash_labels d p ts r light serves xy) with a|b
    · have e := (iff x).mpr ⟨a.1,y,xy⟩
      simp [ex] at e
    · have e := (iff y).mpr ⟨b.2,x,Or.inr no⟩
      simp [ey] at e

/-- The two branches of Lemma 6.4, including the terminal moves in D. -/
theorem side_splice (e : I → Label → X) (light : ∀ a x y, (d L).d x y ≤ (d a).d x y)
    (all : ∀ t, t ∈ ts) (nd : s.Nodup) (n : 5 ≤ s.length)
    (legal : Legal s f side) (serves : ∀ i ∈ s, ∀ t, p i t (f i t) = r t)
    (far : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬ apartCost d e i j ≤ price d p e ts i + price d p e ts j) :
    ∃ (a b : Label) (A : T → Label), a ≠ b ∧
      (∀ t, A t = a ∨ A t = b) ∧ (∀ t, A t = L ∨ A t = side t) ∧
      assigned d ts r A a + assigned d ts r A b ≤
         total s (price d p e ts) + total s (price d p e ts) := by
  have budget := travel_le d p s e ts
  by_cases small : SmallSwitches s f
  · obtain ⟨two,ok,heavy,light'⟩ := endpoint_price d p ts r light n legal serves small
    exact ⟨H2,L,by_endpoint d p ts r s side,by decide,two,ok,
      plus (Cost.trans heavy (Cost.trans (component_le d p s H2 ts) budget))
        (Cost.trans light' budget)⟩
  · have sep := separation d p e ts all far r serves
    obtain ⟨a,b,A,ne,two,ok,pay'⟩ := switch_price d p ts r nd sep legal serves small
    exact ⟨a,b,A,ne,two,ok,Cost.trans pay' (Cost.trans budget (more _ _))⟩

end ServerCover.Travel.SideExact
