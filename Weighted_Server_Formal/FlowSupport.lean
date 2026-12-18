import FlowQuotient

/-! Finite support and labelled lifting (Section 3).
A minimum matching preserves membership in the union of the initial positions
and requests. The matching need not preserve each label's own initial point.
If this stronger requirement is desired, the virtual lift can be followed
by a lazy real strategy whose cost is bounded above by the lift cost. -/
noncomputable section
namespace FlowGroup
open Online
variable {I X : Type} [Fintype I] {w : I → ℝ} {D : X → X → ℝ}
  {O x y : I → X} {rs : List X}

def Known (O : I → X) (rs : List X) (x : I → X) : Prop :=
  ∀ i, (∃ j, x i = O j) ∨ x i ∈ rs

def Own (O : I → X) (rs : List X) (x : I → X) : Prop :=
  ∀ i, x i = O i ∨ x i ∈ rs

def Last (rs : List X) (x : I → X) : Prop :=
  ∀ r, rs.getLast? = some r → serves r x

private theorem step_eq [DecidableEq I] (d : Phase.DistLaws D)
    (w : I → ℝ) (x y : I → X) (i : I) :
    weighted w D y (Function.update y i (x i)) +
      weighted w D (Function.update y i (x i)) x = weighted w D y x := by
  unfold weighted
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j = i
  · subst j; simp [d.zero]
  · simp [Function.update_of_ne h,d.zero]

/-- Virtual moves accumulate displacement. At a hit, copying only the
serving coordinate pays exactly its current displacement. -/
private theorem lazy_path (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    {vs : List ((I → X) → Prop)} {u : ℝ} (p : Phase.Path (weighted w D) x vs y u)
    (rs : List X) (e : vs = rs.map serves) (O : I → X) :
    ∃ z t, Phase.Path (weighted w D) O (rs.map serves) z t ∧
      Own O rs z ∧ Last rs z ∧ (rs = [] → z = O) ∧
      t + weighted w D z y ≤ weighted w D O x + u := by
  classical
  have m := weighted_laws d pos
  induction p generalizing O rs with
  | idle x =>
    have eq : rs = [] := by simpa using e.symm
    subst rs
    exact ⟨O,0,.idle _, fun _ => .inl rfl,by simp [Last],fun _ => rfl,by simp⟩
  | @move x a y qs v _ ih =>
    obtain ⟨z,t,path,own,last,empty,pay⟩ := ih rs e O
    exact ⟨z,t,path,own,last,empty,by linarith only [pay,m.tri O x a]⟩
  | @hit x y vs q v h _ ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj e
      obtain ⟨i,hi⟩ := h
      let a := Function.update O i (x i)
      obtain ⟨z,t,path,own,last,empty,pay⟩ := ih rs tail a
      have hit : serves r a := ⟨i, by simp [a,hi]⟩
      refine ⟨z,_,.move (.hit hit path),?_,?_,by simp,?_⟩
      · intro j
        rcases own j with eq|hm
        · by_cases hj : j = i
          · subst j; right; rw [eq]; simp [a,hi]
          · left; rw [eq]; simp [a,hj]
        · exact .inr (List.mem_cons_of_mem _ hm)
      · cases rs with
        | nil =>
          rw [empty rfl]
          exact fun _ eq => (Option.some.inj eq : r = _ ) ▸ hit
        | cons s ss =>
          exact fun _ eq => last _ (List.getLast?_cons_cons.symm.trans eq)
      · have step : weighted w D O a + weighted w D a x = weighted w D O x :=
          step_eq d w x O i
        linarith only [step,pay]

variable (G : Subgroup (Equiv.Perm I))

theorem predecessor (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {f : (I → X) → ℝ} (work : Phase.Work (dist G w D) O (rs.map serves) f)
    (y : I → X) :
    ∃ z, Own O rs z ∧ Last rs z ∧ f y = f z + dist G w D z y := by
  obtain ⟨π,hπ,p⟩ := lift_path G pres (work y).1
  obtain ⟨z,t,path,own,last,_,bound⟩ := lazy_path d pos p rs rfl O
  rw [(weighted_laws d pos).zero,zero_add] at bound
  obtain ⟨v,q,cheap⟩ := project_path G path
  refine ⟨z,own,last,le_antisymm ?_ ?_⟩
  · have step : Phase.Path (dist G w D) z [] y (dist G w D z y + 0) := .move (.idle _)
    have r := (work z).1.join step
    rw [List.append_nil,add_zero] at r
    exact (work y).2 _ r
  · exact (add_le_add (((work z).2 _ q).trans cheap) (le_perm G _ _ _ _ π hπ)).trans bound

/-- A finite set of representatives works simultaneously for every endpoint.
This follows for any infinite base space as only a finite word has been served. -/
theorem finite_support (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {f : (I → X) → ℝ} (work : Phase.Work (dist G w D) O (rs.map serves) f) :
    ∃ s n, Phase.Supports f (dist G w D) s n ∧
      ∀ i, i < n → Known O rs (s i) ∧ Last rs (s i) := by
  classical
  let U := (Finset.univ.image O) ∪ rs.toFinset
  let project := fun z : I → {x // x ∈ U} => fun i => (z i).val
  let states := (Finset.univ : Finset (I → {x // x ∈ U})).toList.map project
  let good := fun x => decide (Known O rs x ∧ Last rs x)
  let ys := states.filter good
  let s := fun i => ys.getD i O
  have point (i : Nat) (hi : i < ys.length) : s i = ys[i] := by
    simp [s,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  refine ⟨s,ys.length,?_,?_⟩
  · intro y
    obtain ⟨z,own,last,eq⟩ := predecessor G d pos pres work y
    have known : Known O rs z := fun i => (own i).imp (fun e => ⟨i,e⟩) id
    have mem (i : I) : z i ∈ U := by
      apply Finset.mem_union.mpr
      rcases own i with eq'|req
      · exact .inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,eq'.symm⟩)
      · exact .inr (List.mem_toFinset.mpr req)
    have hz : z ∈ ys := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨fun i => ⟨z i,mem i⟩,by simp,rfl⟩,decide_eq_true ⟨known,last⟩⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨i,hi,by rw [point i hi]; exact eq⟩
  · intro i hi
    rw [point i hi]
    exact of_decide_eq_true (List.mem_filter.mp (show ys[i] ∈ ys from List.getElem_mem hi)).2

theorem lift_known (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {ok : List X → Prop} (closed : Closed ok) {A : Strategy X (I → X)}
    (valid : Valid serves ok O A) (known : ∀ t, ok t → Known O t (A t)) :
    ∃ B, Valid serves ok O B ∧ ∀ t, ok t →
      Known O t (B t) ∧ cost (weighted w D) B t = cost (dist G w D) A t := by
  obtain ⟨B,hB,lift⟩ := lift_strategy G (D:=D) pres closed valid
  refine ⟨B,hB,?_⟩
  intro t ht
  obtain ⟨⟨π,_,hπ⟩,pay⟩ := lift t ht
  refine ⟨?_,pay⟩
  rw [hπ]
  exact fun i => known t ht (π i)

/-- Optional strengthening. After an exact virtual lift, copy just one
serving coordinate per request. The new labelled path uses only that
coordinate's own initial point or a revealed request. -/
theorem lift_own (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {ok : List X → Prop} (closed : Closed ok) {A : Strategy X (I → X)}
    (valid : Valid serves ok O A) :
    ∃ B, Valid serves ok O B ∧ ∀ t, ok t →
      Own O t (B t) ∧ cost (weighted w D) B t ≤ cost (dist G w D) A t := by
  classical
  obtain ⟨C,hC,lift⟩ := lift_strategy G (D:=D) pres closed valid
  have m := weighted_laws d pos
  let I₀ := fun (t : List X) (z : I → X) (p : ℝ) =>
    Own O t z ∧ p + weighted w D z (C t) ≤ cost (weighted w D) C t
  have base : I₀ [] O 0 :=
    ⟨fun _ => .inl rfl,by rw [hC.1,m.zero,zero_add,cost_nil]⟩
  have step (t : List X) (r : X) (z : I → X) (p : ℝ) (good : ok (t ++ [r])) (prev : I₀ t z p) :
      ∃ y, serves r y ∧ I₀ (t ++ [r]) y (p + weighted w D z y) := by
    obtain ⟨i,hi⟩ := hC.2 t r good
    let x := C (t ++ [r])
    let y := Function.update z i (x i)
    refine ⟨y,⟨i,by simp [y,x,hi]⟩,?_,?_⟩
    · intro j
      by_cases eq : j = i
      · subst j; right; simp [y,x,hi]
      · rw [show y j = z j by simp [y,eq]]
        exact (prev.1 j).imp id (fun e => List.mem_append_left _ e)
    · have split : weighted w D z y + weighted w D y x = weighted w D z x := step_eq d w x z i
      rw [cost_snoc]
      change p + weighted w D z y + weighted w D y x ≤
        cost (weighted w D) C t + weighted w D (C t) x
      linarith only [split,prev.2,m.tri z (C t) x]
  obtain ⟨B,validB,inv⟩ := followInvariant (d:=weighted w D) closed O I₀ base step
  refine ⟨B,validB,?_⟩
  intro t ht
  obtain ⟨own,pay⟩ := inv t ht
  exact ⟨own,((le_add_of_nonneg_right (m.nn _ _)).trans pay).trans_eq (lift t ht).2⟩

/-- On a genuine metric with positive weights, the zero classes of
the representative pseudometric are exactly the orbits. -/
theorem zero_iff (d : Phase.DistLaws D) (apart : ∀ a b, D a b = 0 → a = b)
    (pos : ∀ i, 0 < w i) :
    dist G w D x y = 0 ↔ ∃ π : Equiv.Perm I, π ∈ G ∧ x = y ∘ π := by
  have m := weighted_laws d (fun i => (pos i).le)
  constructor
  · intro zero
    obtain ⟨π,hπ,best⟩ := attained G w D x y
    refine ⟨π,hπ,?_⟩
    funext i
    apply apart
    have bound := Finset.single_le_sum (f := fun j => w j * D (x j) ((y ∘ π) j))
      (fun j _ => mul_nonneg (pos j).le (d.nn _ _)) (Finset.mem_univ i)
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (bound.trans_eq (best.symm.trans zero)) (pos i)) (d.nn _ _)
  · rintro ⟨π,hπ,rfl⟩
    exact le_antisymm ((le_perm G _ _ _ _ _ hπ).trans_eq (m.zero _)) (m.nn _ _)

omit [Fintype I] in
/-- Each request is a well-defined subset of the orbit space. -/
theorem serves_iff (r : X) (π : Equiv.Perm I) :
    serves r (x ∘ π) ↔ serves r x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨π i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨π.symm i,by simp [hi]⟩

/-- Independent changes of representatives preserve the orbit distance. -/
theorem representative (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {π ρ : Equiv.Perm I} (hp : π ∈ G) (hr : ρ ∈ G) :
    dist G w D (x ∘ π) (y ∘ ρ) = dist G w D x y := by
  have m := laws G d pos pres
  have zero (a : I → X) (σ : Equiv.Perm I) (h : σ ∈ G) : dist G w D (a ∘ σ) a = 0 :=
    le_antisymm ((le_perm G _ _ _ _ _ h).trans_eq ((weighted_laws d pos).zero _)) (m.nn _ _)
  have eq (a b : I → X) (σ : Equiv.Perm I) (h : σ ∈ G) :
      dist G w D (a ∘ σ) b = dist G w D a b := by
    have f := m.tri (a ∘ σ) a b
    have r := m.tri a (a ∘ σ) b
    rw [zero a σ h,zero_add] at f
    rw [m.sym a (a ∘ σ),zero a σ h,zero_add] at r
    exact le_antisymm f r
  rw [eq _ _ π hp,m.sym,eq _ _ ρ hr,m.sym]

end FlowGroup
