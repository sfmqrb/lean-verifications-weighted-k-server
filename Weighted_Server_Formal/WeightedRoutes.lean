import WeightedReal

/-!
The direct real splicing proof produces a pair of paths. Assign each
time to one serving coordinate and shortcut along the two subsequences.
This yields the route format used by the outer argument.
-/
noncomputable section
namespace WeightedReal
open NNReal
open WeightedSplice (F Row Stage served good)
open WalkerTransfer (walkers)
open Transfer (amount sumR route)
variable {X I : Type} (D : Metric X) (r : Nat → X) (ts : List Nat) (w v : ℝ≥0)

private theorem shortAfter (x : X) {xs ys : List X} (sub : xs.Sublist ys) :
    path D.d (x :: xs) ≤ path D.d (x :: ys) := by
  induction sub generalizing x with
  | slnil => exact le_rfl
  | @cons l r y _ ih =>
    apply le_trans (ih x)
    cases r with
    | nil => exact zero_le _
    | cons z zs =>
      simp only [path]
      rw [←add_assoc]
      exact add_le_add_right (D.tri _ _ _) _
  | cons₂ y _ ih => exact add_le_add_left (ih y) _

theorem shortcut {xs ys : List X} (sub : xs.Sublist ys) :
    path D.d xs ≤ path D.d ys := by
  induction sub with
  | slnil => exact le_rfl
  | @cons l r y _ ih =>
    apply le_trans ih
    cases r with
    | nil => exact zero_le _
    | cons z zs => exact le_add_left le_rfl
  | cons₂ y h _ => exact shortAfter D y h

private theorem index {R : Type} (defaultRow : R) (rows : List R)
    (nd : ts.Nodup) (length : rows.length = ts.length) :
    ∃ a : Nat → R, ts.map a = rows := by
  induction ts generalizing rows with
  | nil =>
    have nil : rows = [] := List.length_eq_zero_iff.mp length
    exact ⟨fun _ => defaultRow, by simp [nil]⟩
  | cons t us ih =>
    cases rows with
    | nil => simp at length
    | cons y ys =>
      obtain ⟨nt,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨a,ma⟩ := ih ys nd' (Nat.succ.inj length)
      let b := fun i => if i = t then y else a i
      have eq : us.map b = us.map a := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ t := fun e => nt (e ▸ hj)
        simp [b,ne]
      exact ⟨b, by rw [List.map_cons,eq,ma]; simp [b]⟩

private theorem assigned_cost (c : Nat → Bool) (a : Nat → X)
    (matchesAt : ∀ t ∈ ts, c t → r t = a t) :
    path D.d ((ts.filter c).map r) ≤ path D.d (ts.map a) := by
  have eq : (ts.filter c).map r = (ts.filter c).map a := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨h,ok⟩ := List.mem_filter.mp ht
    exact matchesAt t h ok
  rw [eq]
  exact shortcut D (List.filter_sublist.map _)

theorem assign_rows (nd : ts.Nodup) (rows : List (Row I X))
    (covers : ∀ z ∈ rows, served z)
    (requests : rows.map (fun z => z.1.1.x) = ts.map r) :
    ∃ c : Nat → Bool,
      w * path D.d ((ts.filter (fun t => !(c t))).map r) +
        v * path D.d ((ts.filter c).map r) ≤
      w * lightLen D rows + v * heavyLen D (rows.map Prod.fst) := by
  classical
  have length := congrArg List.length requests
  simp only [List.length_map] at length
  let start := r 0
  let frame : F I X := ⟨start, fun _ => start, fun _ => start⟩
  obtain ⟨a,ma⟩ := index ts ((frame,start),start) rows nd length
  subst rows
  rw [List.map_map] at requests
  have origin : ∀ t ∈ ts, (a t).1.1.x = r t := List.map_inj_left.mp requests
  let c : Nat → Bool := fun t => decide ((a t).1.2 = r t)
  have lc := assigned_cost D r ts (fun t => !(c t)) (fun t => (a t).2) (by
    intro t ht hc
    have v₀ := covers (a t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
    unfold served at v₀
    rw [origin t ht] at v₀
    exact (v₀.resolve_right (by simpa [c] using hc)).symm)
  have hc := assigned_cost D r ts c (fun t => (a t).1.2)
    (fun t _ h => (of_decide_eq_true h).symm)
  refine ⟨c,?_⟩
  unfold lightLen heavyLen
  rw [List.map_map,path_map (fun x y : Row I X => D.d x.2 y.2),path_map (fun x y : Stage I X => D.d x.2 y.2)]
  rw [path_map D.d ts] at lc hc
  exact add_le_add (mul_le_mul_of_nonneg_left lc (zero_le w)) (mul_le_mul_of_nonneg_left hc (zero_le v))

theorem path_amount (f : Nat → X) :
    w * path (fun i j => D.d (f i) (f j)) ts = amount D.toDist w f ts := by
  induction ts with
  | nil => simp [path,amount]
  | cons a ts ih =>
    cases ts with
    | nil => simp [path,amount]
    | cons b ts => rw [path,amount,mul_add,ih]

theorem sum_amount (ids : List I) (l : I → Nat → X) :
    sumR ids (fun i => amount D.toDist w (l i) ts) =
      w * path (fun x y => total ids (fun i => D.d (l i x) (l i y))) ts := by
  induction ts with
  | nil =>
    simp only [path,amount,mul_zero]
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      simp only [sumR,List.foldr_cons,zero_add] at ih ⊢
      exact ih
  | cons a ts ih =>
    cases ts with
    | nil =>
      clear ih
      simp only [path,amount,mul_zero]
      induction ids with
      | nil => rfl
      | cons i ids ih =>
        simp only [sumR,List.foldr_cons,zero_add] at ih ⊢
        exact ih
    | cons b ts =>
      simp only [path,amount,mul_add]
      rw [←ih]
      clear ih
      induction ids with
      | nil => simp [sumR,total]
      | cons i ids e =>
        simp only [sumR,List.foldr_cons,total,List.map_cons,List.sum_cons,mul_add] at e ⊢
        rw [e]
        ring

theorem both_amount (ids : List I) (l h : I → Nat → X) :
    sumR ids (fun i => amount D.toDist w (l i) ts + amount D.toDist v (h i) ts) =
      sumR ids (fun i => amount D.toDist w (l i) ts) +
      sumR ids (fun i => amount D.toDist v (h i) ts) := by
  induction ids with
  | nil => simp [sumR]
  | cons i ids ih =>
    simp only [sumR,List.foldr_cons] at ih ⊢
    rw [ih]
    ring

theorem routes (E : Transfer.Dist X ℝ≥0) (ids : List I) (x : Nat → X) (l h : I → Nat → X)
    (n : Nat) (w v : ℝ≥0) (g : Nat) (wv : w ≤ v) (many : 8*g < ids.length)
    (ok : ∀ t ∈ List.range n, good ids g (walkers x l h t)) :
    ∃ c, route E n w v x c ≤ 14 * sumR ids (fun i =>
      amount E w (l i) (List.range n) + amount E v (h i) (List.range n)) := by
  let S := (List.range n).flatMap (fun t =>
    x t :: ((ids.map fun i => l i t) ++ (ids.map fun i => h i t)))
  let D : Metric X := ⟨E,S⟩
  -- The least feasible bound is the maximum miss count (zero on empty input).
  obtain ⟨γ,valid,min⟩ := WeightedSplice.least
    (p:=fun j => ∀ t ∈ List.range n, good ids j (walkers x l h t)) ⟨g,ok⟩
  have pop : 8*γ < ids.length := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (min g ok)) many
  obtain ⟨rs,pr,serv,pay⟩ := weightedSplicing D ids γ w v wv pop
    ((List.range n).map (walkers x l h)) (by
      intro f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
      exact valid j hj) (by
      intro f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_cons_self⟩)
  have req : rs.map (fun z => z.1.1.x) = (List.range n).map x := by
    have t := congrArg (List.map (fun z : F I X => z.x)) pr
    simpa only [List.map_map, Function.comp_def, walkers] using t
  obtain ⟨c,hc⟩ := assign_rows D x (List.range n) w v List.nodup_range rs serv req
  rw [path_map,path_map,path_amount,path_amount] at hc
  rw [path_map,path_map] at pay
  refine ⟨c,hc.trans ?_⟩
  change _ ≤ 14 * sumR ids (fun i =>
    amount D.toDist w (l i) (List.range n) + amount D.toDist v (h i) (List.range n))
  rw [both_amount,sum_amount,sum_amount]
  exact pay

end WeightedReal
