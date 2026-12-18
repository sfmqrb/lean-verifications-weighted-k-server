import SideBudget

/-!
Theorem 4.1 in terms of walkers and the attained real-valued benchmark.
A list stores one frame per request. Each frame records the requested
point and every walker's two current positions. Times are in input order.
This file also proves isometric restriction of the pair benchmark,
allowing comparisons between the real line and a finite subset.
-/
noncomputable section
namespace RealWalker
open PairBridge WeightedSplice
variable {I X Y T : Type} (D : Transfer.Dist X ℝ) (V : ℝ)

def misses (ids : List I) (f : Frame I X) :=
  count ids (fun i => f.l i ≠ f.x ∧ f.h i ≠ f.x)

def populationCost (ids : List I) (fs : List (Frame I X)) : ℝ :=
  (ids.map fun i =>
    length D.d (fs.map fun f => f.l i) +
    V * length D.d (fs.map fun f => f.h i)).sum

def benchmark (rs : List X) (p : ℝ) :=
  Online.freeCost (two D 1 V) Online.serves rs p

theorem misses_eq (ids : List I) (f : Frame I X) :
    count ids (fun i => f.l i = f.x ∨ f.h i = f.x) + misses ids f = ids.length := by
  classical
  induction ids with
  | nil => rfl
  | cons i t ih =>
    by_cases h : f.l i = f.x ∨ f.h i = f.x
    · have n : ¬(f.l i ≠ f.x ∧ f.h i ≠ f.x) :=
        fun e => h.elim e.1 e.2
      simp [count,misses,List.countP_cons,h,n] at ih ⊢
      omega
    · have n := not_or.mp h
      simp [count,misses,List.countP_cons,h,n.1,n.2] at ih ⊢
      omega

theorem length_mul (w : ℝ) (xs : List X) :
    length (fun x y => w * D.d x y) xs = w * length D.d xs := by
  induction xs with
  | nil => simp [length]
  | cons x t ih =>
    cases t with
    | nil => simp [length]
    | cons y t => rw [length,length,mul_add,ih]

theorem sumR_eq (ids : List I) (f : I → ℝ) :
    Transfer.sumR ids f = (ids.map f).sum := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    simp only [Transfer.sumR, List.foldr_cons, List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem amount_eq (fs : List (Frame I X)) (f : Nat → Frame I X)
    (n : Nat) (eq : (List.range n).map f = fs) (r : Frame I X → X) (a : ℝ) :
    Transfer.amount D a (fun i => r (f i)) (List.range n) =
      a * length D.d (fs.map r) := by
  rw [←length_map,length_mul,←eq,List.map_map]
  rfl

/-- A population with fewer than an eighth missing at any one time.
The two paths attaining the optimum may start anywhere. There is no
assumption on the cardinality of the ambient space. -/
theorem weightedSplicing [Nonempty X] (hv : 1 ≤ V) (ids : List I)
    (many : 1 ≤ ids.length) (fs : List (Frame I X))
    (few : ∀ f ∈ fs, 8 * misses ids f < ids.length) :
    ∃ P, benchmark D V (fs.map Frame.x) P ∧ P ≤ 14 * populationCost D V ids fs := by
  classical
  let x := Classical.arbitrary X
  let init : Frame I X := ⟨x,fun _ => x,fun _ => x⟩
  let f := fun i => fs.getD i init
  have eq : (List.range fs.length).map f = fs := range_get fs init
  let g := (ids.length - 1) / 8
  have pop : 8*g < ids.length := by unfold g; omega
  have legal : ∀ t ∈ List.range fs.length, good ids g (f t) := by
    intro t ht
    have a := misses_eq ids (f t)
    have h := few (f t) (by rw [←eq]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)
    unfold good g
    omega
  obtain ⟨O,e,Q,p,pay⟩ := PairBridge.weightedSplicing D 1 V ids (fun i => (f i).x)
    (fun j i => (f i).l j) (fun j i => (f i).h j) fs.length g zero_le_one hv pop legal
  obtain ⟨P,b⟩ := free_pair_exists D 1 V zero_le_one hv (fs.map Frame.x)
  have orig : (List.range fs.length).map (fun i => (f i).x) = fs.map Frame.x := by
    rw [←eq,List.map_map,List.length_map,List.length_range]
    rfl
  rw [orig] at p
  refine ⟨P,b,(b.2 O e Q p).trans (pay.trans_eq ?_)⟩
  rw [sumR_eq,populationCost]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [amount_eq D fs f _ eq (fun a => a.l i), amount_eq D fs f _ eq (fun a => a.h i),one_mul]

theorem length_sub {d : Y → Y → ℝ} (m : Phase.DistLaws d) {xs ys : List Y}
    (sub : xs.Sublist ys) : length d xs ≤ length d ys := by
  have extra {as bs : List Y} (h : as.Sublist bs) (x : Y) :
      Online.walk d x as ≤ Online.walk d x bs := by
    induction h generalizing x with
    | slnil => exact le_rfl
    | @cons l r y _ ih =>
      rw [Online.walk]
      exact (ih x).trans (Online.walk_triangle m x y r)
    | cons₂ y _ ih =>
      rw [Online.walk,Online.walk]
      exact add_le_add_left (ih y) _
  induction sub with
  | slnil => exact le_rfl
  | cons y _ ih => rw [length_walk]; exact ih.trans (length_drop m _ _)
  | cons₂ y h _ => rw [length_walk,length_walk]; exact extra h y

theorem map_length (E : Transfer.Dist Y ℝ) (f : X → Y)
    (eq : ∀ x y, E.d (f x) (f y) = D.d x y) (xs : List X) :
    length E.d (xs.map f) = length D.d xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t => simp only [List.map_cons,length,eq] at ih ⊢; rw [ih]

theorem pair_length (s : List (Pair X)) :
    length (two D 1 V) s =
      length D.d (s.map fun t => t false) +
      V * length D.d (s.map fun t => t true) := by
  induction s with
  | nil => simp [length]
  | cons x xs ih =>
    cases xs with
    | nil => simp [length]
    | cons y ys =>
      rw [length,ih]
      simp only [List.map_cons,length,two]
      ring

/-- A solution in any larger metric can be replaced by a solution
on an isometric copy of the requests. No retraction of the ambient
metric or geometric convexity is required. -/
theorem restrict [Nonempty X] (E : Transfer.Dist Y ℝ) (hv : 0 ≤ V)
    (f : X → Y) (iso : ∀ x y, E.d (f x) (f y) = D.d x y)
    (rs : List X) {O z : Pair Y} {P : ℝ}
    (h : Phase.Path (two E 1 V) O ((rs.map f).map Online.serves) z P) :
    ∃ O' z' Q, Phase.Path (two D 1 V) O' (rs.map Online.serves) z' Q ∧ Q ≤ P := by
  classical
  let x := Classical.arbitrary X
  let r := fun i => rs.getD i x
  let ts := List.range rs.length
  have req : ts.map r = rs := range_get rs x
  have met := two_laws E 1 V zero_le_one hv
  rw [List.map_map] at h
  obtain ⟨p,hp,b⟩ := Online.path_states (rs:=rs) met h
  let c := fun i => decide (p i true = f (r i))
  have agree (j : Bool) (i : Nat) (hi : i ∈ ts) (hc : c i = j) : f (r i) = p i j := by
    cases j
    · have ne : p i true ≠ f (r i) := by simpa [c] using hc
      have idx := List.mem_range.mp hi
      have serves : Online.serves (f (r i)) (p i) := by
        simpa [Function.comp_apply,r,List.getElem?_eq_getElem idx] using hp i idx
      obtain ⟨a,ha⟩ := serves
      cases a with
      | false => exact ha.symm
      | true => exact False.elim (ne ha)
    · exact (of_decide_eq_true hc).symm
  have selected (j : Bool) (k : Nat → Bool) (hk : ∀ i, k i = true → c i = j) :
      length D.d ((ts.filter k).map r) ≤ length E.d ((ts.map p).map fun s => s j) := by
    rw [←map_length D E f iso,List.map_map,List.map_map]
    have a : (ts.filter k).map (f ∘ r) = (ts.filter k).map (fun i => p i j) := by
      apply List.map_congr_left
      intro i hi
      have m := List.mem_filter.mp hi
      exact agree j i m.1 (hk i m.2)
    rw [a]
    exact length_sub (dist_laws E) (List.filter_sublist.map _)
  obtain ⟨x',y',q⟩ := pair_path D 1 V rs.length r c
  rw [req] at q
  refine ⟨x',y',_,q,?_⟩
  have lo := selected false (fun t => !(c t)) (by simp)
  have hi := selected true c (fun _ h' => h')
  have total := (length_sub met (List.sublist_append_left (ts.map p) [z])).trans
    ((length_drop met O _).trans b)
  rw [pair_length] at total
  rw [Transfer.route,←length_map,←length_map,length_mul,length_mul,one_mul]
  exact (add_le_add lo (mul_le_mul_of_nonneg_left hi hv)).trans total

end RealWalker
