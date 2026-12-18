import BypassCompare

/-!
The free benchmark β in the proof of Theorem 5.4. We check the
attainment of the minimum and its two inequalities separately. Requests
are indexed chronologically by 0, …, n−1, with repeated names allowed.
-/
noncomputable section
namespace Online.By
open scoped Classical

variable {X Y Z : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
variable {x : ℕ → Option X} {y : ℕ → Option Y} {b : ℕ → Z} {z : Z}
variable {n : ℕ} {U V D : ℝ} {p : ℕ → Bool}

section Naming
variable {R : Type} {rx : R → Option X} {ry : R → Option Y}

def named (rx : R → Option X) (ry : R → Option Y) (rs : List R) :=
  ∀ r ∈ rs, (rx r,ry r) ≠ (none,none)

theorem named_closed : Closed (named rx ry) :=
  ⟨by simp [named],fun _ _ h => ⟨fun _ hr => h _ (List.mem_append_left _ hr),
    fun _ hr => h _ (List.mem_append_right _ hr)⟩⟩

theorem bit_named (rx : R → Option X) (rb : R → Z) (rs : List R) :
    named rx (fun r => some (rb r)) rs := by simp [named]

end Naming

abbrev SlotFree (dx : X → X → ℝ) (db : Z → Z → ℝ) (x : ℕ → Option X)
    (b : ℕ → Z) (n : ℕ) := freeCost (Pair.dist dx db) (Pair.hit x (name b)) (List.range n)

def Beta (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ)
    (x : ℕ → Option X) (y : ℕ → Option Y) (b : ℕ → Z) (n : ℕ) (t : ℝ) :=
  ∃ u v, SlotFree dx db x b n u ∧ SlotFree dy db y b n v ∧ t = min u v

private theorem mask (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    {O e : X × Z}
    (h : Phase.Path (Pair.dist dx db) O ((List.range n).map (Pair.hit x (name b))) e U) :
    ∃ p, Partial dx db x b (List.range n) p U := by
  obtain ⟨q,served,cost⟩ := path_states (Pair.metric mx mb) h
  rw [List.length_range,Pair.walk_pair] at cost
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def] at cost
  let f := fun i => (q i).1
  let g := fun i => (q i).2
  let p := isBit b g
  refine ⟨p,f,?_,?_⟩
  · intro i hi off
    have serve : x i = some (f i) ∨ b i = g i := by
      have hs := served i (by simpa using hi)
      rw [List.getElem_range] at hs
      exact hs.imp_right Option.some.inj
    exact serve.resolve_right (fun h => by simp [p,isBit,h] at off)
  · exact (add_le_add (free_quote mx _ _ (List.filter_sublist.map _))
      (free_quote mb _ _ (bit_sub b g _))).trans cost

private theorem ready {T : Type} {d : T → T → ℝ} (m : Phase.DistLaws d)
    (a : T) (s : List T) : walk d (s.headD a) s = freeLen d s := by
  cases s <;> simp [walk,freeLen,m.zero]

private theorem head_in {T : Type} {a : T} {s t : List T} (h : ∀ x ∈ s, x ∈ t) :
    s.headD a ∈ a :: t := by
  cases s with
  | nil => exact List.mem_cons_self
  | cons x xs => exact List.mem_cons_of_mem _ (h _ List.mem_cons_self)

private def initials (x : ℕ → Option X) (b : ℕ → Z) (n : ℕ) (o : X × Z) :=
  (o.1 :: (List.range n).filterMap x).product (o.2 :: (List.range n).map b)

private theorem realize (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (o : X × Z) (h : Partial dx db x b (List.range n) p U) :
    ∃ O ∈ initials x b n o, feasible dx db x (name b) (List.range n) O U := by
  obtain ⟨f,serv,cost⟩ := h
  let xs := take f (fun i => !(p i)) (List.range n)
  let bs := take b p (List.range n)
  let O := (xs.headD o.1,bs.headD o.2)
  obtain ⟨e,path⟩ := projected (b:=b) mx mb O f p serv
  refine ⟨O,List.mem_product.mpr ⟨head_in ?_,head_in ?_⟩,e,_,path,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨inr,off⟩ := List.mem_filter.mp hi
    exact List.mem_filterMap.mpr ⟨i,inr,serv i inr (by simpa using off)⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨i,(List.mem_filter.mp hi).1,rfl⟩
  · change walk dx (xs.headD o.1) xs + walk db (bs.headD o.2) bs ≤ _
    rw [ready mx,ready mb]
    exact cost

private theorem minimum (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (o : X × Z) (x : ℕ → Option X) (b : ℕ → Z) (n : ℕ) :
    ∃ t, SlotFree dx db x b n t := by
  have opt (O : X × Z) : ∃ t, Phase.Opt (Pair.dist dx db) O
      ((List.range n).map (Pair.hit x (name b))) t :=
    (Pair.regular mx mb (ok:=fun _ => True)
      (fun rs _ => bit_named x b rs) O _ trivial).1
  have mem : o ∈ initials x b n o := List.mem_product.mpr ⟨List.mem_cons_self,List.mem_cons_self⟩
  obtain ⟨a,_,best⟩ := Phase.gated_min_list le_total _ (List.ne_nil_of_mem mem)
    (fun s => (opt s).choose)
  obtain ⟨e,path⟩ := (opt a).choose_spec.1
  refine ⟨_,⟨a,e,path⟩,?_⟩
  intro s t v h
  obtain ⟨_,taken⟩ := mask mx mb h
  obtain ⟨O,hO,_,_,p,cost⟩ := realize mx mb o taken
  exact (best O hO).trans (((opt O).choose_spec.2 _ _ p).trans cost)

theorem beta_exists (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (o : State X Y Z) (x : ℕ → Option X) (y : ℕ → Option Y) (b : ℕ → Z) (n : ℕ) :
    ∃ t, Beta dx dy db x y b n t := by
  obtain ⟨u,hu⟩ := minimum mx mb (o.1.1,o.2) x b n
  obtain ⟨v,hv⟩ := minimum my mb (o.1.2,o.2) y b n
  exact ⟨min u v,u,v,hu,hv,rfl⟩


private theorem one_le (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (free : SlotFree dx db x b n U) (h : Partial dx db x b (List.range n) p V) : U ≤ V := by
  obtain ⟨o,_,_⟩ := free.1
  obtain ⟨_,_,_,_,path,price⟩ := realize mx mb o h
  exact (free.2 _ _ _ path).trans price

private theorem one_nonneg (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (free : SlotFree dx db x b n U) : 0 ≤ U := by
  obtain ⟨_,_,path⟩ := free.1
  exact ((Pair.metric mx mb).nn _ _).trans (path.direct (Pair.metric mx mb))

theorem beta_zero (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (chain : Pattern b z (List.range n)) (no : ∀ i ∈ List.range n, b i ≠ z)
    (free : Beta dx dy db x y b n U) : U = 0 := by
  obtain ⟨u,v,fu,fv,rfl⟩ := free
  obtain ⟨o,_,_⟩ := fu.1
  obtain ⟨_,constant⟩ := flat chain no
  have taken : Partial dx db x b (List.range n) (fun _ => true) 0 := by
    refine ⟨fun _ => o.1,by simp,?_⟩
    rw [free_constant mb constant]
    simp [take,freeLen]
  exact le_antisymm ((min_le_left _ _).trans (one_le mx mb fu taken))
    (le_min (one_nonneg mx mb fu) (one_nonneg my mb fv))

theorem beta_splice (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (legal : Legal x y b z (List.range n))
    (free : Beta dx dy db x y b n U)
    {w : State X Y Z → ℝ} (fw : Phase.FreeWork (dist dx dy db) ((List.range n).map (hit x y b)) w)
    {v : ℕ → State X Y Z} (sep : Phase.Independent (dist dx dy db) w v 3) :
    U ≤ Phase.sum (fun i => w (v i)) 3 := by
  by_cases has : ∃ i ∈ List.range n, b i = z
  · obtain ⟨u,t,fu,ft,rfl⟩ := free
    obtain ⟨_,q0⟩ := (fw (v 0)).1
    obtain ⟨_,q1⟩ := (fw (v 1)).1
    obtain ⟨_,q2⟩ := (fw (v 2)).1
    obtain ⟨t0⟩ := extract mx my mb q0
    obtain ⟨t1⟩ := extract mx my mb q1
    obtain ⟨t2⟩ := extract mx my mb q2
    obtain ⟨_,_,taken⟩ := splice mx my mb t0 t1 t2 legal.1 legal.2 has
      (sep 0 1 (by decide) (by decide) (by decide)) (sep 0 2 (by decide) (by decide) (by decide))
      (sep 1 2 (by decide) (by decide) (by decide))
    simp only [Phase.sum,zero_add]
    rcases taken with a|a
    · exact (min_le_left _ _).trans (one_le mx mb fu a)
    · exact (min_le_right _ _).trans (one_le my mb ft a)
  · rw [beta_zero mx my mb legal.2 (fun i hi e => has ⟨i,hi,e⟩) free]
    apply Phase.sumNN
    intro i _
    obtain ⟨_,p⟩ := (fw (v i)).1
    exact ((metric mx my mb).nn _ _).trans (p.direct (metric mx my mb))

private theorem use_slot (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (free : SlotFree dx db x b n U) (empty : ∀ i ∈ List.range n, b i = z → x i = none) :
    ∃ p, Forced b z p (List.range n) ∧ Partial dx db x b (List.range n) p U := by
  obtain ⟨_,_,path⟩ := free.1
  obtain ⟨p,h⟩ := mask mx mb path
  refine ⟨p,?_,h⟩
  obtain ⟨f,serv,_⟩ := h
  intro i hi e
  cases off : p i
  · have bad := serv i hi off
    simp [empty i hi e] at bad
  · rfl

/-- Some projected offline path costs at most D+2β. The third projection
is required only on segments without a reset. -/
theorem beta_compare (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (legal : Legal x y b z (List.range n))
    (free : Beta dx dy db x y b n U) {o : State X Y Z}
    (opt : Phase.Opt (dist dx dy db) o ((List.range n).map (hit x y b)) D) :
    let K := D + 2 * U
    feasible dx db x (name b) (List.range n) (o.1.1,o.2) K ∨
    feasible dy db y (name b) (List.range n) (o.1.2,o.2) K ∨
    ((∀ i ∈ List.range n, b i ≠ z) ∧ feasible dx dy x y (List.range n) o.1 K) := by
  obtain ⟨_,path⟩ := opt.1
  obtain ⟨a⟩ := extract mx my mb path
  by_cases has : ∃ i ∈ List.range n, b i = z
  · obtain ⟨u,t,fu,ft,rfl⟩ := free
    rcases le_total u t with h|h
    · rw [min_eq_left h]
      obtain ⟨_,hp,taken⟩ := use_slot mx mb fu (fun i hi e => ((legal.1 i hi).mpr e).1)
      exact (compare mx my mb a legal.1 legal.2 has hp taken).imp_right Or.inl
    · rw [min_eq_right h]
      obtain ⟨_,hp,taken⟩ := use_slot my mb ft (fun i hi e => ((legal.1 i hi).mpr e).2)
      obtain ⟨a'⟩ := a.swap
      have rev : Tokens y x b z (List.range n) := fun i hi => and_comm.trans (legal.1 i hi)
      rcases compare my mx mb a' rev legal.2 has hp taken with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  · have no : ∀ i ∈ List.range n, b i ≠ z := fun i hi e => has ⟨i,hi,e⟩
    rw [beta_zero mx my mb legal.2 no free,mul_zero,add_zero]
    rcases no_reset mx my mb a legal.2 no with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨no,h⟩)

end Online.By
