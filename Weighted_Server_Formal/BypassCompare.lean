import BypassTrace

/-!
From the choice of one slot and the bit to a projection with a prescribed
initial state. If the optimal path ever meets the chosen slot at an
assigned request, both coordinates can reach their free paths. Otherwise
the opposite slot and the union of bit services suffice.
-/
noncomputable section
namespace Online.By
open scoped Classical
variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
variable {x : ℕ → Option X} {y : ℕ → Option Y} {b : ℕ → Z} {z : Z}
variable {ts : List ℕ} {o e : State X Y Z} {t U : ℝ}

def feasible (dx : X → X → ℝ) (dy : Y → Y → ℝ) (x : ℕ → Option X) (y : ℕ → Option Y)
    (ts : List ℕ) (O : X × Y) (K : ℝ) :=
  ∃ e T, Phase.Path (Pair.dist dx dy) O (ts.map (Pair.hit x y)) e T ∧ T ≤ K

def name (b : ℕ → Z) (i : ℕ) : Option Z := some (b i)

/-- The serving path at the chosen slot requests and at the chosen bit
requests, beginning at the true starting point. -/
theorem projected (mx : Phase.DistLaws dx) (mb : Phase.DistLaws db)
    (O : X × Z) (f : ℕ → X) (p : ℕ → Bool)
    (serv : ∀ i ∈ ts, p i = false → x i = some (f i)) :
    ∃ e, Phase.Path (Pair.dist dx db) O (ts.map (Pair.hit x (name b))) e
      (walk dx O.1 (take f (fun i => !(p i)) ts) + walk db O.2 (take b p ts)) := by
  induction ts generalizing O with
  | nil =>
    simp only [take,List.filter_nil,List.map_nil,walk,add_zero]
    exact ⟨O,.idle _⟩
  | cons i ts ih =>
    have aux := fun o => ih o (fun j hj => serv j (by simp [hj]))
    cases eq : p i with
    | false =>
      obtain ⟨e,path⟩ := aux (f i,O.2)
      have serve : Pair.hit x (name b) i (f i,O.2) := Or.inl (serv i (by simp) eq)
      have h := Phase.Path.move (x:=O) (Phase.Path.hit serve path)
      simp only [take,List.filter_cons,eq,Bool.not_false,if_true,Bool.false_eq_true,
        if_false,List.map_cons,walk]
      simp only [Pair.dist,mb.zero,add_zero,take,←add_assoc] at h
      exact ⟨e,h⟩
    | true =>
      obtain ⟨e,path⟩ := aux (O.1,b i)
      have serve : Pair.hit x (name b) i (O.1,b i) := Or.inr rfl
      have h := Phase.Path.move (x:=O) (Phase.Path.hit serve path)
      simp only [take,List.filter_cons,eq,Bool.not_true,if_true,Bool.false_eq_true,
        if_false,List.map_cons,walk]
      simp only [Pair.dist,mx.zero,zero_add,take] at h
      rw [add_left_comm]
      exact ⟨e,h⟩

theorem meet (mx : Phase.DistLaws dx) (O : X) (u v : List X)
    (i : X) (hi : i ∈ u) (hj : i ∈ v) :
    walk dx O u ≤ walk dx O v + 2*freeLen dx u := by
  cases u with
  | nil => cases hi
  | cons a u =>
    have h := Bypass.meeting (Pair.liftD mx) O a i v u hj hi (Pair.lift_symm mx) (Pair.lift_zero mx)
    have q := NNReal.coe_le_coe.mpr h
    simp only [NNReal.coe_add,Pair.itinerary_coe] at q
    rw [freeLen,two_mul]
    exact q

theorem Trace.swap (a : Trace dx dy db x y b ts o e t) :
    Nonempty (Trace dy dx db y x b ts ((o.1.2,o.1.1),o.2) ((e.1.2,e.1.1),e.2) t) := by
  refine ⟨⟨a.Yp,a.Xp,a.Bp,fun i hi => ?_,a.lastY,a.lastX,?_⟩⟩
  · exact (a.serves i hi).imp_left Or.symm
  · rw [add_comm (walk dy _ _)]
    exact a.price

theorem compare (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (a : Trace dx dy db x y b ts o e t)
    (legal : Tokens x y b z ts) (chain : Pattern b z ts) (reset : ∃ i ∈ ts, b i = z)
    {p : ℕ → Bool} (hp : Forced b z p ts) (taken : Partial dx db x b ts p U) :
    feasible dx db x (name b) ts (o.1.1,o.2) (t+2*U) ∨
    feasible dy db y (name b) ts (o.1.2,o.2) (t+2*U) := by
  obtain ⟨f,serv,cost⟩ := taken
  have ax : 0 ≤ a.boundX := walk_nonneg mx _ _
  have ay : 0 ≤ a.boundY := walk_nonneg my _ _
  have ab : 0 ≤ a.boundB := walk_nonneg mb _ _
  have hb : Forced b z (isBit b a.Bp) ts := a.forced legal
  by_cases found : ∃ i ∈ ts, p i = false ∧ f i = a.Xp i
  · obtain ⟨i,hi,off,atX⟩ := found
    obtain ⟨j,hj,resetJ⟩ := reset
    have mx' : walk dx o.1.1 (take f (fun k => !(p k)) ts) ≤
        a.boundX + 2*freeLen dx (take f (fun k => !(p k)) ts) :=
      meet mx _ _ _ (f i) (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [off]⟩,rfl⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,atX.symm⟩))
    have mb' : walk db o.2 (take b p ts) ≤ a.boundB + 2*freeLen db (take b p ts) :=
      meet mb _ _ _ (b j) (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,hp j hj resetJ⟩,rfl⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,(of_decide_eq_true (hb j hj resetJ)).symm⟩))
    obtain ⟨e',path⟩ := projected (b:=b) mx mb (o.1.1,o.2) f p serv
    refine Or.inl ⟨e',_,path,?_⟩
    dsimp only
    linarith only [a.total,mx',mb',cost,ay]
  · let q := joinB (isBit b a.Bp) p
    have side : ∀ i ∈ ts, q i = false → y i = some (a.Yp i) := by
      intro i hi h
      simp only [q,joinB,Bool.or_eq_false_iff] at h
      have away : b i ≠ a.Bp i := fun eq => by
        have h' : isBit b a.Bp i = true := decide_eq_true eq
        exact Bool.false_ne_true (h.1.symm.trans h')
      exact ((a.serves i hi).resolve_right away).resolve_left
        (fun hx => found ⟨i,hi,h.2,Option.some.inj ((serv i hi h.2).symm.trans hx)⟩)
    obtain ⟨e',path⟩ := projected (b:=b) my mb (o.1.2,o.2) a.Yp q side
    have my' : walk dy o.1.2 (take a.Yp (fun i => !(q i)) ts) ≤ a.boundY :=
      walk_shortcut my _ ((List.filter_sublist.map _).trans (List.sublist_append_left _ _))
    have mb' : walk db o.2 (take b q ts) ≤ a.boundB + 2*freeLen db (take b p ts) :=
      ((merge mb chain hb hp reset).2 o.2).trans (add_le_add_right
        (walk_shortcut mb _ ((bit_sub _ _ _).trans (List.sublist_append_left _ _))) _)
    have nn : 0 ≤ freeLen dx (take f (fun i => !(p i)) ts) := by
      cases take f (fun i => !(p i)) ts with
      | nil => exact le_rfl
      | cons => exact walk_nonneg mx _ _
    refine Or.inr ⟨e',_,path,?_⟩
    dsimp only
    linarith only [a.total,my',mb',cost,ax,nn]

theorem no_reset (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (a : Trace dx dy db x y b ts o e t)
    (chain : Pattern b z ts) (none : ∀ i ∈ ts, b i ≠ z) :
    feasible dx db x (name b) ts (o.1.1,o.2) t ∨ feasible dx dy x y ts o.1 t := by
  have ax : 0 ≤ a.boundX := walk_nonneg mx _ _
  have ay : 0 ≤ a.boundY := walk_nonneg my _ _
  have ab : 0 ≤ a.boundB := walk_nonneg mb _ _
  by_cases found : ∃ i ∈ ts, b i = a.Bp i
  · obtain ⟨i,hi,visit⟩ := found
    obtain ⟨leaf,constant⟩ := flat chain none
    obtain ⟨e',path⟩ := projected (b:=b) (x:=x) (ts:=ts) mx mb (o.1.1,o.2)
      a.Xp (fun _ => true) (by simp)
    have charge : walk db o.2 (take b (fun _ => true) ts) ≤ a.boundB +
        2*freeLen db (take b (fun _ => true) ts) :=
      meet mb _ _ _ (b i) (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,rfl⟩,rfl⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,visit.symm⟩))
    rw [free_constant mb constant,mul_zero,add_zero] at charge
    refine Or.inl ⟨e',_,path,?_⟩
    have zero : take a.Xp (fun _ => !true) ts = [] := by simp [take]
    rw [zero,walk,zero_add]
    exact charge.trans ((le_add_of_nonneg_left (add_nonneg ax ay)).trans a.total)
  · right
    have aux (u : List ℕ) (s : X × Y) (cover : ∀ i ∈ u, Pair.hit x y i (a.Xp i,a.Yp i)) :
        ∃ k, Phase.Path (Pair.dist dx dy) s (u.map (Pair.hit x y)) k
          (walk dx s.1 (u.map a.Xp) + walk dy s.2 (u.map a.Yp)) := by
      induction u generalizing s with
      | nil => simp only [List.map_nil,walk,add_zero]; exact ⟨s,.idle _⟩
      | cons i u ih =>
        obtain ⟨k,pk⟩ := ih (a.Xp i,a.Yp i) (fun j hj => cover j (by simp [hj]))
        have h := Phase.Path.move (x:=s) (Phase.Path.hit (cover i (by simp)) pk)
        simp only [Pair.dist] at h
        simp only [List.map_cons,walk]
        rw [add_add_add_comm]
        exact ⟨k,h⟩
    obtain ⟨k,hk⟩ := aux ts o.1 (fun i hi => (a.serves i hi).resolve_right (fun h => found ⟨i,hi,h⟩))
    refine ⟨k,_,hk,?_⟩
    exact (add_le_add (Pair.walk_drop_end mx _ _ _) (Pair.walk_drop_end my _ _ _)).trans
      ((le_add_of_nonneg_right ab).trans a.price)

end Online.By
