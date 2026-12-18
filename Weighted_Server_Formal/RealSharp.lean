import RealWalker
import Sharp

/-!
Proposition 4.2. The population uses only four points, while its competitor
can use the entire real line. The same real-valued benchmark and miss count
as in Theorem 4.1 occur on both sides of the threshold.
-/
noncomputable section
namespace RealWalker
open PairBridge WeightedSplice Sharp

def realLine : Transfer.Dist ℝ ℝ where
  d x y := |x-y|
  zero := by simp
  sym := abs_sub_comm
  tri := abs_sub_le

variable (n : Nat)

def finiteLine : Transfer.Dist Point ℝ where
  d x y := ((Sharp.line n).d x y : ℝ)
  zero x := by rw [(Sharp.line n).refl, Nat.cast_zero]
  sym x y := by rw [(Sharp.line n).sym]
  tri x y z := by rw [←Nat.cast_add];exact Nat.cast_le.mpr ((Sharp.line n).tri x y z)

def location (x : Point) : ℝ := pos n x

theorem isometry (x y : Point) :
    realLine.d (location n x) (location n y) = (finiteLine n).d x y := by
  change |(pos n x : ℝ) - pos n y| = ((pos n x - pos n y + (pos n y - pos n x) : Nat) : ℝ)
  rcases le_total (pos n x) (pos n y) with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem location_inj (hn : 2 ≤ n) : Function.Injective (location n) := by
  intro x y h
  have z := isometry n x y
  rw [h,realLine.zero] at z
  exact Sharp.apart n hn x y (Nat.cast_eq_zero.mp z.symm)

def displayFrame (f : F0) : Frame Nat ℝ :=
  ⟨location n f.x,location n ∘ f.l,location n ∘ f.h⟩

theorem exact_miss (hn : 2 ≤ n) (f : F0) (hf : f ∈ exampleInput (n*n) n) :
    misses walkers (displayFrame n f) = 1 := by
  have h := misses_eq walkers (displayFrame n f)
  have inj := location_inj n hn
  have countEq :
      count walkers (fun i => (displayFrame n f).l i = (displayFrame n f).x ∨
        (displayFrame n f).h i = (displayFrame n f).x) = 7 := by
    simp only [displayFrame,Function.comp_apply,inj.eq_iff]
    rcases List.mem_append.mp hf with h|h <;>
      obtain ⟨b,t,e⟩ := inPhase h <;> subst f <;> exact oneMiss _ _ _
  rw [countEq,show walkers.length = 8 from rfl] at h
  omega

theorem real_cost_coordinate (l : F0 → Nat → Point) (ids : List Nat) (fs : List F0) :
    (ids.map (fun i => length realLine.d (fs.map fun f => location n (l f i)))).sum =
      ((path (fun x y => total ids (fun i => (line n).d (l x i) (l y i))) fs : Nat) : ℝ) := by
  induction fs with
  | nil => simp [path,length]
  | cons f t ih =>
    cases t with
    | nil => simp [path,length]
    | cons g fs =>
      simp only [List.map_cons,length,isometry] at ih ⊢
      rw [List.sum_map_add, ih,path,Nat.cast_add]
      simp only [total,Nat.cast_list_sum,List.map_map,Function.comp_def,finiteLine]

theorem pop_fee (fs : List F0) :
    populationCost realLine ((n*n : Nat) : ℝ) walkers (fs.map (displayFrame n)) =
      ((path (L (line n) walkers) fs + (n*n)*path (H (line n) walkers) fs : Nat) : ℝ) := by
  simp only [populationCost,List.map_map,Function.comp_def,displayFrame]
  rw [List.sum_map_add,List.sum_map_mul_left,
    real_cost_coordinate n Frame.l walkers fs,real_cost_coordinate n Frame.h walkers fs,
    Nat.cast_add,Nat.cast_mul (n*n)]
  rfl

def rowState (r : R0) : Pair Point := tuple r.2 r.1.2

private theorem record {x z : Pair Point} {cost : ℝ}
    {qs : List (Pair Point → Prop)} (h : Phase.Path (two (finiteLine n) 1 ((n*n:Nat):ℝ)) x qs z cost) :
    ∀ fs : List F0, qs = (fs.map Frame.x).map Online.serves →
      ∃ rows, tracks rows fs ∧ Online.walk (two (finiteLine n) 1 ((n*n:Nat):ℝ))
        x (rows.map rowState) ≤ cost := by
  have metric := two_laws (finiteLine n) 1 ((n*n:Nat):ℝ) zero_le_one (Nat.cast_nonneg _)
  induction h with
  | idle x =>
    intro fs eq
    cases fs with
    | nil => exact ⟨[],⟨rfl,by simp⟩,le_rfl⟩
    | cons => simp at eq
  | @move x y z qs cost _ ih =>
    intro fs eq
    obtain ⟨rows,tr,pay⟩ := ih fs eq
    exact ⟨rows,tr,(Online.walk_triangle metric x y _).trans (add_le_add_left pay _)⟩
  | @hit x z qs r cost serve _ ih =>
    intro fs eq
    cases fs with
    | nil => simp at eq
    | cons f fs =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      obtain ⟨rows,tr,pay⟩ := ih fs eq'
      let a : R0 := ((f,x true),x false)
      have svc : served a := by
        obtain ⟨i,hx⟩ := serve
        cases i with
        | true => exact Or.inr hx
        | false => exact Or.inl hx
      refine ⟨a::rows,⟨congrArg (List.cons f) tr.1,?_⟩,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with e|h
        · subst r;exact svc
        exact tr.2 _ h
      · have eqx : rowState a = x := by funext b; cases b <;> rfl
        rw [List.map_cons,eqx,Online.walk,metric.zero,zero_add]
        exact pay

theorem real_fee (rows : List R0) :
    length (two (finiteLine n) 1 ((n*n:Nat):ℝ)) (rows.map rowState) =
      ((lightLen (line n) rows + (n*n)*heavyLen (line n) (rows.map Prod.fst) : Nat) : ℝ) := by
  unfold lightLen heavyLen
  rw [path_map]
  induction rows with
  | nil => simp [length,path]
  | cons a rs ih =>
    cases rs with
    | nil => simp [length,path]
    | cons b rs =>
      rw [List.map_cons,List.map_cons,length]
      simp only [List.map_cons,path,Nat.cast_add,Nat.cast_mul] at ih ⊢
      rw [ih]
      simp only [two,rowState,tuple,finiteLine]
      ring

theorem real_lower {x z : Pair Point} {P : ℝ}
    (h : Phase.Path (two (finiteLine n) 1 ((n*n:Nat):ℝ)) x
      (((exampleInput (n*n) n).map Frame.x).map Online.serves) z P) :
    (((n*n)*(n-1):Nat):ℝ) ≤ P := by
  obtain ⟨rows,tr,pay⟩ := record n h _ rfl
  have met := two_laws (finiteLine n) 1 ((n*n:Nat):ℝ) zero_le_one (Nat.cast_nonneg _)
  have bound := (length_drop met x _).trans pay
  rw [real_fee] at bound
  exact (Nat.cast_le.mpr (Sharp.lower n tr)).trans bound

/-- Eight walkers miss exactly once in total at each request. Their
requests and positions use at most four points, but the optimal serving
pair can start and move anywhere on the full real line. -/
theorem sharp (C : ℝ) :
    ∃ (V : ℝ) (ids : List Nat) (fs : List (Frame Nat ℝ)) (P : ℝ),
      1 ≤ V ∧ ids.Nodup ∧ ids.length = 8 ∧
      (∀ f ∈ fs, misses ids f = 1) ∧
      (∃ points : List ℝ, points.Nodup ∧ points.length = 4 ∧
        ∀ f ∈ fs, f.x ∈ points ∧ ∀ i ∈ ids, f.l i ∈ points ∧ f.h i ∈ points) ∧
      benchmark realLine V (fs.map Frame.x) P ∧ C * populationCost realLine V ids fs < P := by
  let K := ⌈C⌉₊
  let n := 22*K+2
  let V : ℝ := ((n*n:Nat):ℝ)
  let fs := exampleInput (n*n) n
  let rs := fs.map (displayFrame n)
  have hn : 2 ≤ n := by unfold n; omega
  have hv : 1 ≤ V := by
    have l : 1 ≤ n*n := by nlinarith
    unfold V; exact_mod_cast l
  obtain ⟨P,b⟩ := free_pair_exists realLine 1 V zero_le_one hv (rs.map Frame.x)
  refine ⟨V,walkers,rs,P,hv,by decide,rfl,?_,?_,b,?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact exact_miss n hn g hg
  · let pts := [(false,false),(false,true),(true,false),(true,true)].map (location n)
    have mem (a : Point) : location n a ∈ pts := by
      rcases a with ⟨a,b⟩
      cases a <;> cases b <;> simp [pts]
    refine ⟨pts,List.Nodup.map (location_inj n hn) (by decide),rfl,?_⟩
    intro f hf
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨mem _,fun _ _ => ⟨mem _,mem _⟩⟩
  obtain ⟨x,y,path⟩ := b.1
  have eq : rs.map Frame.x = (fs.map Frame.x).map (location n) := by
    simp [rs,displayFrame,Function.comp_def]
  rw [eq] at path
  obtain ⟨x',y',Q,p,le⟩ := restrict (finiteLine n) V realLine (zero_le_one.trans hv)
    (location n) (isometry n) (fs.map Frame.x) path
  have price := (real_lower n p).trans le
  have strict : K * (WeightedSplice.path (L (line n) walkers) fs +
      (n*n)*WeightedSplice.path (H (line n) walkers) fs) < (n*n)*(n-1) := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K (upper n hn))
    rw [← Nat.mul_assoc, Nat.mul_comm (n*n) (n-1)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold n;omega) (Nat.mul_pos (by omega) (by omega))
  apply lt_of_lt_of_le _ price
  unfold rs V
  rw [pop_fee]
  have cast := (Nat.cast_lt (α:=ℝ)).mpr strict
  rw [Nat.cast_mul K] at cast
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _)) cast

end RealWalker
