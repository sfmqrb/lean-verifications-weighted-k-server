import Mathlib.Algebra.BigOperators.Ring.Finset
import FlowLink
import Servers
import Journey

/-! Real metric realization of the circulation. The extracted lists of
times can share requests. Each copy of a supplied link can be charged once.
The hypothesis on codes is local to permutations of selected assignments.
It is discharged by relabelling the two endpoints within the same orbit. -/
noncomputable section
namespace FlowCost
open Online FlowLink
variable {I X κ : Type} [Fintype I] [DecidableEq I] [DecidableEq κ]
variable {D : X → X → ℝ}

def fare (D : X → X → ℝ) (r : Nat → X) (ij : Nat × Nat) := D (r ij.1) (r ij.2)

def price (D : X → X → ℝ) (r : Nat → X) (ts : List Nat) :=
  ((links ts).map (fare D r)).sum

def first (r : Nat → X) (x : X) (ts : List Nat) := (ts.map r).headD x

def trim (t : Nat) (ts : List Nat) := if t ∈ ts then ts.tail else ts

theorem trim_sub {t : Nat} {ts p : List Nat} (nd : t ∉ ts)
    (h : p.Sublist (t::ts)) : (trim t p).Sublist ts := by
  rcases List.sublist_cons_iff.mp h with h|⟨q,rfl,h⟩
  · have no : t ∉ p := fun ht => nd (h.subset ht)
    simpa [trim,no] using h
  · simpa [trim] using h

theorem trim_covers {t u : Nat} {ts p : List Nat} (nd : t ∉ ts)
    (h : p.Sublist (t::ts)) (ht : u ∈ ts) (hp : u ∈ p) : u ∈ trim t p := by
  rcases List.sublist_cons_iff.mp h with h|⟨q,rfl,_⟩
  · have no : t ∉ p := fun hm => nd (h.subset hm)
    simpa [trim,no] using hp
  · have ne : u ≠ t := fun e => nd (e ▸ ht)
    simpa [trim,ne] using hp

theorem first_serves {t : Nat} {ts p : List Nat} (r : Nat → X) (x : X) (nd : t ∉ ts)
    (h : p.Sublist (t::ts)) (hp : t ∈ p) : first r x p = r t := by
  rcases List.sublist_cons_iff.mp h with h|⟨q,rfl,_⟩
  · exact False.elim (nd (h.subset hp))
  · rfl

theorem step_price (d : Phase.DistLaws D) (r : Nat → X) (x : X) (t : Nat) (p : List Nat) :
    price D r p = D (first r x p) (first r (first r x p) (trim t p)) + price D r (trim t p) := by
  unfold trim
  split
  · cases p with
    | nil => simp [first,d.zero]
    | cons i is =>
      cases is with
      | nil => simp [first,d.zero,price,links]
      | cons j js =>
        change ((links (i::j::js)).map (fare D r)).sum =
          D (r i) (r j) + price D r (j::js)
        rw [show links (i::j::js) = (i,j)::links (j::js) by rfl,List.map_cons,List.sum_cons]
        rfl
  · have same : first r (first r x p) p = first r x p := by cases p <;> rfl
    rw [same,d.zero,zero_add]

omit [DecidableEq I] in
theorem realize_plans (d : Phase.DistLaws D) (r : Nat → X)
    (ts : List Nat) (nd : ts.Nodup) (plan : I → List Nat)
    (sub : ∀ i, (plan i).Sublist ts) (cover : ∀ t ∈ ts, ∃ i, t ∈ plan i) (x : I → X) :
    ∃ z, Phase.Path (weighted (fun _ : I => 1) D)
      (fun i => first r (x i) (plan i)) ((ts.map r).map serves) z (∑ i, price D r (plan i)) := by
  induction ts generalizing plan x with
  | nil =>
    have empty : ∀ i, plan i = [] := fun i => List.sublist_nil.mp (sub i)
    simp only [empty,List.map_nil,show price D r [] = 0 from rfl,Finset.sum_const_zero]
    exact ⟨_,.idle _⟩
  | cons t ts ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp nd
    let y := fun i => first r (x i) (plan i)
    let next := fun i => trim t (plan i)
    let z := fun i => first r (y i) (next i)
    have sub' : ∀ i, (next i).Sublist ts := fun i => trim_sub notin (sub i)
    have cover' : ∀ u ∈ ts, ∃ i, u ∈ next i := by
      intro u hu
      obtain ⟨i,hi⟩ := cover u (List.mem_cons_of_mem _ hu)
      exact ⟨i,trim_covers notin (sub i) hu hi⟩
    obtain ⟨i,hi⟩ := cover t (by simp)
    have hit : serves (r t) y := ⟨i,first_serves r _ notin (sub i) hi⟩
    obtain ⟨endpt,tail⟩ := ih nodup next sub' cover' y
    have charge : (∑ i, price D r (plan i)) =
        weighted (fun _ : I => 1) D y z + ∑ i, price D r (next i) := by
      unfold weighted
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [one_mul]
      exact step_price d r (x j) t (plan j)
    rw [charge]
    exact ⟨endpt,.hit hit (.move tail)⟩

theorem sum_fin (k : Nat) (p : Fin k → List Nat) (f : List Nat → ℝ) :
    (∑ i, f (p i)) = ((List.ofFn p).map f).sum := by
  have eq : (List.finRange k).toFinset = Finset.univ := by
    ext i
    simp [List.mem_finRange]
  rw [List.ofFn_eq_map,List.map_map,← List.sum_toFinset _ (List.nodup_finRange k),eq]
  rfl

theorem realize_lists (d : Phase.DistLaws D) (r : Nat → X)
    (ts : List Nat) (nd : ts.Nodup) (k : Nat) (paths : List (List Nat))
    (count : paths.length ≤ k) (sub : ∀ p ∈ paths, p.Sublist ts)
    (cover : ∀ t ∈ ts, t ∈ paths.flatten) :
    ∃ x z, Phase.Path (weighted (fun _ : Fin k => 1) D)
      x ((ts.map r).map serves) z (paths.map (price D r)).sum := by
  let padded := paths ++ List.replicate (k-paths.length) []
  have len : padded.length = k := by simp [padded]; omega
  let p := fun i : Fin k => padded[i.val]'(by rw [len]; exact i.isLt)
  have rebuild : List.ofFn p = padded := by
    refine List.ext_getElem (by simp [len]) ?_
    intro i hi hj
    rw [List.getElem_ofFn]
  have sub' (i : Fin k) : (p i).Sublist ts := by
    have hi : p i ∈ padded := by rw [←rebuild]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    rcases List.mem_append.mp hi with h|h
    · exact sub _ h
    · rw [(List.mem_replicate.mp h).2]; exact List.nil_sublist _
  have cover' (t : Nat) (ht : t ∈ ts) : ∃ i, t ∈ p i := by
    obtain ⟨q,mq,hq⟩ := List.mem_flatten.mp (cover t ht)
    have hp : q ∈ padded := List.mem_append_left _ mq
    rw [←rebuild] at hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨i,hq⟩
  obtain ⟨z,hz⟩ := realize_plans d r ts nd p sub' cover' (fun _ => r 0)
  rw [sum_fin,rebuild] at hz
  have same : (padded.map (price D r)).sum = (paths.map (price D r)).sum := by
    simp [padded,price,links]
  rw [same] at hz
  exact ⟨_,z,hz⟩

theorem walk_shorter (d : Phase.DistLaws D) {xs ys : List X} (h : xs.Sublist ys)
    (x : X) : walk D x xs ≤ walk D x ys := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | @cons l l' y sub ih =>
    rw [walk]
    exact (walk_triangle d x y _).trans (add_le_add_left (ih y) _)
  | @cons₂ l l' y sub ih =>
    rw [walk,walk]
    exact add_le_add_left (ih y) _

theorem price_tail (D : X → X → ℝ) (r : Nat → X) (i : Nat) (ts : List Nat) :
    price D r (i::ts) = walk D (r i) (ts.map r) := by
  induction ts generalizing i with
  | nil => rfl
  | cons j js ih =>
    change ((links (i::j::js)).map (fare D r)).sum = _
    rw [show links (i::j::js) = (i,j)::links (j::js) by rfl,List.map_cons,
      List.sum_cons,List.map_cons,walk,← ih]
    rfl

theorem price_walk (d : Phase.DistLaws D) (r : Nat → X) (x : X) (ts : List Nat) :
    price D r ts ≤ walk D x (ts.map r) := by
  cases ts with
  | nil => exact le_rfl
  | cons t ts =>
    rw [price_tail,List.map_cons,walk]
    exact le_add_of_nonneg_left (d.nn _ _)

omit [DecidableEq I] in
theorem weighted_walk (D : X → X → ℝ) (w : I → ℝ) (x : I → X) (ys : List (I → X)) :
    walk (weighted w D) x ys = ∑ i, w i * walk D (x i) (ys.map fun y => y i) := by
  induction ys generalizing x with
  | nil => simp [walk]
  | cons y ys ih =>
    rw [walk,ih,weighted,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.map_cons,walk,mul_add]

theorem sum_flat {A B : Type} (xs : List A) (f : A → List B) (g : B → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem supplied_cost (d : Phase.DistLaws D) (w : I → ℝ) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (low : ∀ i, w₀ ≤ w i) (r : Nat → X) (ts : List Nat) (x y : I → X)
    (state : Nat → I → X) (a : Nat → I)
    (hit : ∀ t ∈ ts, state t (a t) = r t) :
    w₀ * ((supplied Finset.univ.toList ts a).map (fare D r)).sum ≤
      walk (weighted w D) x (ts.map state ++ [y]) := by
  rw [weighted_walk,supplied,sum_flat,←List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let sub := ts.filter fun t => decide (a t = i)
  have eq : sub.map r = (sub.map state).map fun z => z i := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t hm
    have ⟨ht,he⟩ := List.mem_filter.mp hm
    have ei : a t = i := of_decide_eq_true he
    rw [Function.comp_apply,←ei,hit t ht]
  have short : (sub.map state).Sublist (ts.map state ++ [y]) :=
    (List.filter_sublist.map state).trans (List.sublist_append_left _ _)
  have h := price_walk d r (x i) sub
  rw [eq] at h
  exact (mul_le_mul_of_nonneg_left (h.trans (walk_shorter d (short.map (fun z => z i)) _)) hw₀).trans
    (mul_le_mul_of_nonneg_right (low i) (walk_nonneg d _ _))

theorem endpoint (d : Phase.DistLaws D) (x y z : X) (xs : List X)
    (h : y ∈ xs) : D z y ≤ walk D x (xs ++ [z]) := by
  have sub : [y,z].Sublist (xs ++ [z]) :=
    (List.singleton_sublist.mpr h).append_right [z]
  have cost := walk_shorter d sub x
  rw [walk,walk,walk,add_zero,← d.sym z y] at cost
  exact (le_add_of_nonneg_left (d.nn _ _)).trans cost

omit [DecidableEq I] in
theorem close (d : Phase.DistLaws D) (w : I → ℝ) (pos : ∀ i, 0 ≤ w i)
    (x y u v : I → X) (as bs : List (I → X)) (π : Equiv.Perm I)
    (hw : ∀ i, w (π i) = w i)
    (meet : ∀ i, ∃ z, z ∈ as.map (fun a => a i) ∧ z ∈ bs.map (fun b => b (π i))) :
    weighted w D y (v ∘ π) ≤ walk (weighted w D) x (as ++ [y]) +
      walk (weighted w D) u (bs ++ [v]) := by
  rw [weighted_walk,weighted_walk,← Equiv.sum_comp π
    (fun i => w i * walk D (u i) ((bs ++ [v]).map (fun z => z i))),
    ← Finset.sum_add_distrib,weighted]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨z,ha,hb⟩ := meet i
  rw [hw i,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos i)
  rw [Function.comp_apply,List.map_append,List.map_append,List.map_singleton,List.map_singleton]
  refine (d.tri _ z _).trans (add_le_add (endpoint d _ _ _ _ ha) ?_)
  rw [d.sym]
  exact endpoint d _ _ _ _ hb

theorem sum_range (f : Nat → ℝ) (m : Nat) : ((List.range m).map f).sum = Phase.sum f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Phase.sum]
    simp

theorem mul_sum {A : Type} (w : ℝ) (xs : List A) (f : A → ℝ) :
    w * (xs.map f).sum = (xs.map fun x => w * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,ih]

omit [DecidableEq I] in
private theorem assign (w : I → ℝ) (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (i₀ : I) (r : Nat → X) (rs : List X) (eq : (List.range rs.length).map r = rs)
    (m : Nat) (start last : Nat → I → X) (bill : Nat → ℝ)
    (paths : ∀ j < m, Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j)) :
    ∃ (state : Nat → Nat → I → X) (a : Nat → Nat → I), ∀ j < m,
      (∀ t ∈ List.range rs.length, state j t (a j t) = r t) ∧
      walk (weighted w D) (start j) (((List.range rs.length).map (state j)) ++ [last j]) ≤ bill j := by
  have aux : ∀ j, ∃ (p : Nat → I → X) (a : Nat → I), j < m →
      (∀ t ∈ List.range rs.length, p t (a t) = r t) ∧
      walk (weighted w D) (start j) (((List.range rs.length).map p) ++ [last j]) ≤ bill j := by
    intro j
    by_cases hj : j < m
    · obtain ⟨p,hp,hcost⟩ := path_states (weighted_laws d pos) (paths j hj)
      have hits : ∀ t, ∃ i, t ∈ List.range rs.length → p t i = r t := by
        intro t
        by_cases ht : t < rs.length
        · obtain ⟨i,hi⟩ := hp t ht
          have er : r t = rs[t] := by
            have hle : t < ((List.range rs.length).map r).length := by simp [ht]
            have hh := List.getElem_of_eq eq hle
            rw [List.getElem_map,List.getElem_range] at hh
            exact hh
          exact ⟨i,fun _ => hi.trans er.symm⟩
        · exact ⟨i₀,fun hm => False.elim (ht (List.mem_range.mp hm))⟩
      obtain ⟨a,ha⟩ := Classical.axiomOfChoice hits
      exact ⟨p,a,fun _ => ⟨ha,hcost⟩⟩
    · exact ⟨fun _ => start j,fun _ => i₀,fun h => False.elim (hj h)⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice aux
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice hp
  exact ⟨p,a,ha⟩

theorem splice (D : X → X → ℝ) (d : Phase.DistLaws D) (w : I → ℝ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (rs : List X)
    (m : Nat) (start last : Nat → I → X) (bill : Nat → ℝ)
    (paths : ∀ j < m, Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j))
    (P : ℝ) (free : freeCost (weighted (fun _ : Fin (Fintype.card I - 1) => 1) D) serves rs P)
    (twoI : 2 ≤ Fintype.card I)
    (code : List I → κ) (keys : List κ)
    (cover : ∀ p, p.Perm (Finset.univ : Finset I).toList → code p ∈ keys)
    (two : 2 ≤ m) (many : keys.length < m)
    (sep : ∀ j < m, ∀ l < m, j < l → ∀ ts : List Nat, ts.Sublist (List.range rs.length) →
      ∀ a b : Nat → I, (ts.map a).Perm (Finset.univ : Finset I).toList →
        (ts.map b).Perm (Finset.univ : Finset I).toList → code (ts.map a) = code (ts.map b) →
        ∃ π : Equiv.Perm I, (∀ i, w (π i) = w i) ∧ (∀ t ∈ ts, π (a t) = b t) ∧
          bill j + bill l < weighted w D (last j) ((last l) ∘ π)) :
    w₀ * P ≤ Phase.sum bill m := by
  let labs := (Finset.univ : Finset I).toList
  let times := List.range rs.length
  have pos (i : I) : 0 ≤ w i := hw₀.le.trans (low i)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let r := fun i => rs.getD i (start 0 i₀)
  have eq : times.map r = rs := by
    refine List.ext_getElem (by simp [times]) ?_
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    simp [r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  obtain ⟨p,a,hp⟩ := assign w d pos i₀ r rs eq m start last bill paths
  let runs := (List.range m).map a
  have valid : ∀ g ∈ runs, ∀ t < rs.length, g t ∈ labs := by simp [labs]
  have far : ∀ ts : List Nat, ts.Sublist times →
      runs.Pairwise fun b c => (ts.map b).Perm labs → (ts.map c).Perm labs →
        code (ts.map b) ≠ code (ts.map c) := by
    intro ts sub
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_)
    intro j l jmem lmem jl pa pb same
    have hj := List.mem_range.mp jmem
    have hl := List.mem_range.mp lmem
    obtain ⟨π,hπ,align,impossible⟩ := sep j hj l hl jl ts sub (a j) (a l) pa pb same
    have meet : ∀ i, ∃ z, z ∈ (times.map (p j)).map (fun u => u i) ∧
        z ∈ (times.map (p l)).map (fun u => u (π i)) := by
      intro i
      have hm : i ∈ ts.map (a j) := pa.mem_iff.mpr (by simp [labs])
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      have h := sub.subset ht
      refine ⟨r t,?_,?_⟩
      · exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,h,rfl⟩,(hp j hj).1 t h⟩
      · rw [align t ht]
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,h,rfl⟩,(hp l hl).1 t h⟩
    have hc := close d w pos (start j) (last j) (start l) (last l) _ _ π hπ meet
    exact (not_lt_of_ge (hc.trans (add_le_add (hp j hj).2 (hp l hl).2))) impossible
  obtain ⟨out,count,sub,cov,unused,perm⟩ := FlowLink.splice labs rs.length runs code keys cover
    (by simpa [runs] using two) (by simpa [runs] using many) valid far
  have nout : out.length ≤ Fintype.card I - 1 := by simpa [labs] using count
  obtain ⟨x,z,path⟩ := realize_lists d r times List.nodup_range _ out nout sub
    (fun t ht => cov t (List.mem_range.mp ht))
  rw [eq] at path
  have hpath := free.2 x z _ path
  have paid : (out.map (price D r)).sum ≤
      ((runs.flatMap (supplied labs times)).map (fare D r)).sum := by
    have e := (perm.map (fare D r)).sum_eq
    rw [List.map_append,List.sum_append,sum_flat out links] at e
    unfold times
    rw [e]
    exact le_add_of_nonneg_right (List.sum_nonneg fun a ha => by
      obtain ⟨edge,_,rfl⟩ := List.mem_map.mp ha
      exact d.nn _ _)
  refine (mul_le_mul_of_nonneg_left (hpath.trans paid) hw₀.le).trans ?_
  rw [sum_flat,mul_sum,←sum_range]
  unfold runs
  rw [List.map_map]
  refine List.sum_le_sum ?_
  intro j hj
  obtain ⟨hit,cost⟩ := hp j (List.mem_range.mp hj)
  exact (supplied_cost d w w₀ hw₀.le low r times (start j) (last j) (p j) (a j) hit).trans cost

end FlowCost
