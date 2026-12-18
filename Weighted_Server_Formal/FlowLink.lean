import Flow
import Decompose

/-! The path-cover lemma with no network hypotheses. A run maps request times
to serving labels. Every consecutive link is drawn from the corresponding
label's subsequence, with multiplicities preserved across runs. -/
namespace FlowLink
open IntegralFlow IntegralFlow.Lower ServerFlow

variable {α κ : Type} [DecidableEq α] [DecidableEq κ]

def links (ts : List Nat) := ts.zip ts.tail

def supplied (labs : List α) (ts : List Nat) (r : Nat → α) :=
  labs.flatMap fun i => links (ts.filter fun t => decide (r t = i))

inductive V
| s
| a (t : Nat)
| b (t : Nat)
| z
deriving DecidableEq

def arc (e : Nat × Nat) : Arc V := (.b e.1, .a e.2)

def fixed (ts : List Nat) : List (Arc V) :=
  ts.map fun t => (.a t,.b t)

/-- The residual capacities after subtracting the mandatory copy of
each middle arc. All three original capacities are n + k. -/
def wide (n k : Nat) (ts : List Nat) : List (Arc V) :=
  ts.flatMap fun t => List.replicate (n+k) (.s,.a t) ++ List.replicate (n+k-1) (.a t,.b t) ++
    List.replicate (n+k) (.b t,.z)

def free (n k : Nat) (es : List (Nat × Nat)) :=
  wide n k (List.range n) ++ es.map arc

def mark (p : Cut V) (t : Nat) := leaves p (.a t) (.b t)

def event (p : Cut V) (r : Nat → α) (t : Nat) : Event α :=
  if p (.a t) then
    if p (.b t) then .inside (r t) else .selected (r t)
  else .outside (r t)

omit [DecidableEq α] in
theorem chosen_eq (p : Cut V) (r : Nat → α) (ts : List Nat) :
    chosen (ts.map (event p r)) = (ts.filter (mark p)).map r := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ha : p (.a t) <;> cases hb : p (.b t) <;>
      simp [event,chosen,mark,leaves,ha,hb,ih]

def charge (p : Cut V) (prev : Bool) (t : Nat) : Nat :=
  if !prev && p (.a t) then 1 else 0

def fees (p : Cut V) : Bool → List Nat → Nat
  | _, [] => 0
  | prev, t :: ts => charge p prev t + fees p (p (.b t)) ts

theorem fees_le (p : Cut V) (ts : List Nat) (prev : Bool) :
    fees p true ts ≤ fees p prev ts := by
  cases ts with
  | nil => exact Nat.le_refl _
  | cons t ts =>
    simp [fees,charge]

theorem first_fees (p : Cut V) (ts : List Nat) :
    fees p true ts = capacity ((links ts).map arc) (complement p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => simp [fees,charge,links,capacity]
    | cons u us =>
      have eq : links (t::u::us) = (t,u)::links (u::us) := rfl
      rw [eq]
      rw [fees, fees] at *
      unfold capacity at *
      simp [arc,List.countP_cons,complement,leaves,charge] at *
      omega

def next (avail : List α) (i : α) (inside : Bool) : List α :=
  if inside then if i ∈ avail then avail else i::avail else avail.erase i

theorem enter_eq (p : Cut V) (r : Nat → α) (t : Nat) (ts : List Nat) (avail : List α)
    (ok : p (.b t) = true → p (.a t) = true) :
    entering avail ((t::ts).map (event p r)) =
      charge p (decide (r t ∈ avail)) t +
        entering (next avail (r t) (p (.b t))) (ts.map (event p r)) := by
  cases ha : p (.a t) <;> cases hb : p (.b t) <;>
    by_cases mem : r t ∈ avail <;>
      simp [ha,hb,mem,event,charge,entering,next] at *
  all_goals contradiction

theorem sum_bound (before after : α → Nat) (debt : Nat) {i : α}
    (same : ∀ j, j ≠ i → before j = after j)
    (bound : debt + after i ≤ before i)
    {labs : List α} (mem : i ∈ labs) :
    debt + (labs.map after).sum ≤ (labs.map before).sum := by
  have both (j : α) : after j ≤ before j := by
    by_cases ne : j = i
    · subst j; omega
    · rw [same j ne]; exact Nat.le_refl _
  have term : ∀ xs : List α, (xs.map after).sum ≤ (xs.map before).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (both a) ih
  induction labs with
  | nil => simp at mem
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · have ht := term as
      omega
    · have h1 := ih h
      have h2 := both a
      omega

def debt (p : Cut V) (r : Nat → α) (ts : List Nat) (avail : List α) (i : α) : Nat :=
  fees p (decide (i ∈ avail)) (ts.filter fun t => decide (r t = i))

theorem enter_le (p : Cut V) (r : Nat → α) (labs avail : List α) (ts : List Nat)
    (ok : ∀ t ∈ ts, p (.b t) = true → p (.a t) = true)
    (valid : ∀ t ∈ ts, r t ∈ labs) :
    entering avail (ts.map (event p r)) ≤ (labs.map (debt p r ts avail)).sum := by
  induction ts generalizing avail with
  | nil => simp [entering]
  | cons t ts ih =>
    let a := next avail (r t) (p (.b t))
    rw [enter_eq p r t ts avail (ok _ (by simp))]
    have h := ih a (fun u hu => ok _ (List.mem_cons_of_mem _ hu))
      (fun u hu => valid _ (List.mem_cons_of_mem _ hu))
    refine Nat.le_trans (Nat.add_le_add_left h _)
      (sum_bound _ _ _ ?_ ?_ (valid t (by simp)))
    · intro j ne
      have keep : j ∈ a ↔ j ∈ avail := by
        unfold a next
        split
        · split
          · rfl
          · simp [ne]
        · exact List.mem_erase_of_ne ne
      simp [debt,keep,Ne.symm ne]
    · simp only [debt,List.filter_cons,decide_eq_true_eq,if_pos rfl,fees]
      apply Nat.add_le_add_left
      cases hx : p (.b t) with
      | false => cases decide (r t ∈ a) <;> first | exact fees_le p _ _ | exact Nat.le_refl _
      | true =>
        have yes : r t ∈ a := by simp [a,next,hx]; split <;> simp_all
        rw [decide_eq_true yes]
        exact Nat.le_refl _

theorem enter_supplied (p : Cut V) (r : Nat → α) (labs : List α) (ts : List Nat)
    (ok : ∀ t ∈ ts, p (.b t) = true → p (.a t) = true)
    (valid : ∀ t ∈ ts, r t ∈ labs) :
    entering labs (ts.map (event p r)) ≤
       capacity ((supplied labs ts r).map arc) (complement p) := by
  refine Nat.le_trans (enter_le p r labs labs ts ok valid) ?_
  have term (xs : List α) (sub : xs ⊆ labs) :
      (xs.map (debt p r ts labs)).sum = capacity ((supplied xs ts r).map arc) (complement p) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have mem : i ∈ labs := sub (by simp)
      have tail : xs ⊆ labs := fun _ h => sub (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.sum_cons,ih tail]
      unfold supplied
      rw [List.flatMap_cons,List.map_append,cap_add]
      simp [debt,mem,first_fees]
  rw [term labs (fun _ h => h)]
  exact Nat.le_refl _

theorem total_le (p : Cut V) (runs : List (Nat → α)) (labs : List α) (ts : List Nat)
    (ok : ∀ t ∈ ts, p (.b t) = true → p (.a t) = true)
    (valid : ∀ r ∈ runs, ∀ t ∈ ts, r t ∈ labs) :
    total labs (runs.map fun r => ts.map (event p r)) ≤
      capacity ((runs.flatMap (supplied labs ts)).map arc) (complement p) := by
  induction runs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [List.flatMap_cons,List.map_append,cap_add]
    exact Nat.add_le_add (enter_supplied p r labs ts ok (valid _ (by simp)))
      (ih (fun s hs => valid _ (List.mem_cons_of_mem _ hs)))

theorem huge (p : Cut V) (t n k : Nat) (ts : List Nat) (hm : t ∈ ts)
    (bad : (p .s = false ∧ p (.a t) = true) ∨
      (p (.a t) = false ∧ p (.b t) = true) ∨ (p (.b t) = false ∧ p .z = true)) :
    n + k ≤ capacity (fixed ts) (complement p) + capacity (wide n k ts) (complement p) := by
  induction ts with
  | nil => simp at hm
  | cons u us ih =>
    rw [wide,List.flatMap_cons,cap_add]
    have fix : fixed (u::us) = [(.a u,.b u)] ++ fixed us := rfl
    rw [fix,cap_add]
    rcases List.mem_cons.mp hm with rfl|h
    · rw [cap_add,cap_add]
      rcases bad with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
        simp [capacity,List.countP_replicate,complement,leaves,h₁,h₂] <;> omega
    · have h' := ih h
      unfold wide at h'
      omega

theorem cuts (labs : List α) (n : Nat) (runs : List (Nat → α))
    (code : List α → κ) (keys : List κ)
    (cover : ∀ p, p.Perm labs → code p ∈ keys)
    (two : 2 ≤ runs.length) (many : keys.length < runs.length)
    (valid : ∀ r ∈ runs, ∀ t < n, r t ∈ labs)
    (sep : ∀ ts : List Nat, ts.Sublist (List.range n) →
      runs.Pairwise fun r s => (ts.map r).Perm labs → (ts.map s).Perm labs →
        code (ts.map r) ≠ code (ts.map s)) (p : Cut V) :
    capacity (fixed (List.range n)) p ≤ capacity
      (fixed (List.range n) ++ (free n labs.length (runs.flatMap (supplied labs (List.range n))) ++
        List.replicate (labs.length-1) (.z,.s))) (complement p) := by
  rw [cap_add,cap_add,free,cap_add]
  have count : capacity (fixed (List.range n)) p =
      ((List.range n).filter (mark p)).length := by
    rw [fixed,capacity,List.countP_map,List.countP_eq_length_filter]; rfl
  rw [count]
  have lim := List.length_filter_le (mark p) (List.range n)
  rw [List.length_range] at lim
  by_cases he : n + labs.length ≤ capacity (fixed (List.range n)) (complement p) +
      capacity (wide n labs.length (List.range n)) (complement p)
  · omega
  by_cases zero : ((List.range n).filter (mark p)).length = 0
  · omega
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero zero))
  obtain ⟨hm,hmark⟩ := List.mem_filter.mp ht
  have ha : p (.a t) = true := (Bool.and_eq_true _ _ |>.mp hmark).1
  have hb : p (.b t) = false := by simp [mark,leaves] at hmark; exact hmark.2
  have hs : p .s = true := by
    cases h : p .s with
    | true => rfl
    | false => exact False.elim (he (huge p t n labs.length _ hm (.inl ⟨h,ha⟩)))
  have hz : p .z = false := by
    cases h : p .z with
    | false => rfl
    | true => exact False.elim (he (huge p t n labs.length _ hm (.inr (.inr ⟨hb,h⟩))))
  have back : capacity (List.replicate (labs.length - 1) (V.z,V.s)) (complement p)
      = labs.length - 1 := by
    simp [capacity,List.countP_replicate,complement,leaves,hs,hz]
  rw [back]
  have ok : ∀ u ∈ List.range n, p (.b u) = true → p (.a u) = true := by
    intro u hu yes
    cases h : p (.a u) with
    | true => rfl
    | false => exact False.elim (he (huge p u n labs.length _ hu (.inr (.inl ⟨h,yes⟩))))
  let traces := runs.map fun r => (List.range n).map (event p r)
  have parts : Separated labs code traces := by
    unfold Separated traces
    rw [List.pairwise_map]
    simp only [chosen_eq]
    exact sep _ List.filter_sublist
  have hbound := cut_bound labs traces code keys ((List.range n).filter (mark p)).length cover
    (by simpa [traces] using two) (by simpa [traces] using many) (by
      intro tr htr
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp htr
      rw [chosen_eq,List.length_map]) parts
  have htot := total_le p runs labs (List.range n) ok
    (fun r hr u hu => valid r hr u (List.mem_range.mp hu))
  unfold traces at hbound
  omega

/-- Every used arc follows one of the four permitted forms. -/
inductive Legal (n : Nat) : Arc V → Prop where
  | start (i : Nat) (lt : i < n) : Legal n (.s,.a i)
  | hit (i : Nat) (lt : i < n) : Legal n (.a i,.b i)
  | jump (i j : Nat) (lt : i < j) (lim : j < n) : Legal n (.b i,.a j)
  | stop (i : Nat) (lt : i < n) : Legal n (.b i,.z)

def rank (n : Nat) : V → Nat
  | .s => 0
  | .a i => 2*i+1
  | .b i => 2*i+2
  | .z => 2*n+1

theorem Legal.ranked {n : Nat} {e : Arc V} (h : Legal n e) :
    rank n e.1 < rank n e.2 := by
  cases h <;> simp only [rank] <;> omega

theorem increasing (ts : List Nat) (n : Nat) (sorted : ts.Pairwise (· < ·))
    (small : ∀ t ∈ ts, t < n) (ij : Nat × Nat) (hm : ij ∈ links ts) :
    ij.1 < ij.2 ∧ ij.2 < n := by
  induction ts with
  | nil => simp [links] at hm
  | cons i ts ih =>
    cases ts with
    | nil => simp [links] at hm
    | cons j rest =>
      change ij ∈ (i,j)::links (j::rest) at hm
      obtain ⟨lt,hs⟩ := List.pairwise_cons.mp sorted
      rcases List.mem_cons.mp hm with rfl|h
      · exact ⟨lt j (by simp),small _ (by simp)⟩
      · exact ih hs (fun t ht => small t (List.mem_cons_of_mem _ ht)) h

theorem legal_all (n : Nat) (labs : List α) (runs : List (Nat → α)) :
    ∀ e ∈ fixed (List.range n) ++ free n labs.length (runs.flatMap (supplied labs (List.range n))),
      Legal n e := by
  intro e he
  rcases List.mem_append.mp he with hf|hx
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact .hit i (List.mem_range.mp hi)
  rcases List.mem_append.mp hx with hw|hl
  · obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hw
    have lt := List.mem_range.mp hi
    rcases List.mem_append.mp hm with both|last
    · rcases List.mem_append.mp both with start|hit
      · rw [(List.mem_replicate.mp start).2]
        exact .start i lt
      · rw [(List.mem_replicate.mp hit).2]
        exact .hit i lt
    · rw [(List.mem_replicate.mp last).2]
      exact .stop i lt
  · obtain ⟨⟨i,j⟩,hm,rfl⟩ := List.mem_map.mp hl
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
    obtain ⟨lt,lim⟩ := increasing _ n (List.pairwise_lt_range.filter _)
      (fun t ht => List.mem_range.mp (List.mem_filter.mp ht).1) _ ha
    exact .jump i j lt lim

def hitTime : Arc V → Option Nat
  | (.a i, .b _) => some i
  | _ => none

def getLink : Arc V → Option (Nat × Nat)
  | (.b i,.a j) => some (i,j)
  | _ => none

def visits (x : V) (es : List (Arc V)) : List Nat :=
  match x with
  | .b i => i :: es.filterMap hitTime
  | _ => es.filterMap hitTime

theorem route {x y : V} {es : List (Arc V)} {n : Nat}
    (h : Route x y es) (dst : y = .z) (legal : ∀ e ∈ es, Legal n e) :
    (visits x es).Pairwise (· < ·) ∧
    (∀ t ∈ visits x es, t < n) ∧
    (∀ i, x = .a i → ∃ rest, visits x es = i :: rest) ∧
    es.filterMap getLink = links (visits x es) := by
  induction h with
  | stop t => subst t; simp [visits,links]
  | @step src x y es tail ih =>
    obtain ⟨ordered,small,head,link⟩ := ih dst
      (fun e he => legal _ (List.mem_cons_of_mem _ he))
    have edge := legal (src,x) (by simp)
    cases edge with
    | start i lt =>
      refine ⟨ordered,small,?_,link⟩
      simp
    | hit i lt =>
      refine ⟨ordered,small,?_,link⟩
      intro j eq
      cases eq
      exact ⟨_,rfl⟩
    | jump i j lt lim =>
      obtain ⟨ts,heq⟩ := head j rfl
      change es.filterMap hitTime = j::ts at heq
      change (es.filterMap hitTime).Pairwise (· < ·) at ordered
      change es.filterMap getLink = links (es.filterMap hitTime) at link
      rw [heq] at ordered link
      have order : (i::j::ts).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_,ordered⟩
        intro t hmem
        rcases List.mem_cons.mp hmem with rfl|ht
        · exact lt
        · exact Nat.lt_trans lt ((List.pairwise_cons.mp ordered).1 _ ht)
      refine ⟨?_,?_,?_,?_⟩
      · change (i :: es.filterMap hitTime).Pairwise (· < ·)
        rw [heq]; exact order
      · intro t ht
        change t ∈ i::es.filterMap hitTime at ht
        rcases List.mem_cons.mp ht with rfl|ht'
        · exact Nat.lt_trans lt lim
        · exact small t ht'
      · simp
      · change (i,j)::es.filterMap getLink = links (i::es.filterMap hitTime)
        rw [link,heq]
        rfl
    | stop i lt =>
      cases tail with
      | stop => simp [visits,links,hitTime,getLink,lt]
      | step =>
        have ho := legal _ (List.mem_cons_of_mem _ (List.mem_cons_self))
        cases ho

theorem sub_range (ts : List Nat) (n start : Nat) (ordered : ts.Pairwise (· < ·))
    (small : ∀ t ∈ ts, start ≤ t ∧ t < start + n) :
    ts.Sublist (List.range' start n) := by
  induction n generalizing start ts with
  | zero =>
    cases ts with
    | nil => exact List.nil_sublist _
    | cons a rest => have h := small a (by simp); omega
  | succ n ih =>
    rw [List.range'_succ]
    cases ts with
    | nil => exact List.nil_sublist _
    | cons a rest =>
      obtain ⟨lt,ord⟩ := List.pairwise_cons.mp ordered
      have h := small a (by simp)
      by_cases eq : a = start
      · subst a
        apply List.Sublist.cons₂
        refine ih rest _ ord ?_
        intro t ht
        have h₁ := lt t ht
        have h₂ := small t (List.mem_cons_of_mem _ ht)
        omega
      · apply List.Sublist.cons
        refine ih _ _ ordered ?_
        intro t ht
        have h₂ := small t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · omega
        · have h₁ := lt t ht; omega

theorem no_fixed (ts : List Nat) : (fixed ts).filterMap getLink = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact ih

theorem no_wide (n k : Nat) (ts : List Nat) : (wide n k ts).filterMap getLink = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [wide,List.filterMap_replicate,getLink] at ih ⊢
    exact ih

theorem extract (n k : Nat) (es : List (Nat × Nat)) :
    (free n k es).filterMap getLink = es := by
  rw [free,List.filterMap_append,no_wide,List.nil_append]
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.filterMap_cons,arc,getLink,ih]

theorem splice (labs : List α) (n : Nat) (runs : List (Nat → α))
    (code : List α → κ) (keys : List κ)
    (cover : ∀ p, p.Perm labs → code p ∈ keys)
    (two : 2 ≤ runs.length) (many : keys.length < runs.length)
    (valid : ∀ r ∈ runs, ∀ t < n, r t ∈ labs)
    (sep : ∀ ts : List Nat, ts.Sublist (List.range n) →
      runs.Pairwise fun r s => (ts.map r).Perm labs → (ts.map s).Perm labs →
        code (ts.map r) ≠ code (ts.map s)) :
    ∃ paths : List (List Nat), paths.length ≤ labs.length-1 ∧
      (∀ p ∈ paths, p.Sublist (List.range n)) ∧
      (∀ t < n, t ∈ paths.flatten) ∧
      ∃ unused, (runs.flatMap (supplied labs (List.range n))).Perm (paths.flatMap links ++ unused) := by
  let es := runs.flatMap (supplied labs (List.range n))
  let mandatory := fixed (List.range n)
  let optional := free n labs.length es
  have allEdges : ∀ e ∈ mandatory ++ optional, Legal n e := legal_all n labs runs
  obtain ⟨used,unused,paths,hperm,hcnt,hcov,hr⟩ := path_cover mandatory optional .s .z
    (labs.length-1) (rank n) (Nat.zero_le _) (fun e he => (allEdges e he).ranked)
    (cuts labs n runs code keys cover two many valid sep)
  have ok (path) (hpath : path ∈ paths) : ∀ e ∈ path, Legal n e := by
    intro e hm
    have hin := hcov.mem_iff.mpr (List.mem_flatten.mpr ⟨path,hpath,hm⟩)
    apply allEdges
    rcases List.mem_append.mp hin with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hperm.mem_iff.mpr (List.mem_append_left _ h))
  refine ⟨paths.map (List.filterMap hitTime),?_,?_,?_,?_⟩
  · rw [List.length_map]; exact hcnt
  · intro p hp
    obtain ⟨path,hpath,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ord,small,_,_⟩ := route (hr _ hpath) rfl (ok path hpath)
    rw [List.range_eq_range']
    apply sub_range _ _ _ ord
    intro t ht
    exact ⟨Nat.zero_le _, by simpa using small t ht⟩
  · intro t ht
    rw [← List.filterMap_flatten]
    have hh : (V.a t,V.b t) ∈ mandatory :=
      List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩
    exact List.mem_filterMap.mpr ⟨_,hcov.mem_iff.mp (List.mem_append_left _ hh),rfl⟩
  · have hfree := hperm.filterMap getLink
    unfold optional at hfree
    rw [extract,List.filterMap_append] at hfree
    have hhit := hcov.filterMap getLink
    unfold mandatory at hhit
    rw [List.filterMap_append,no_fixed,List.nil_append,List.filterMap_flatten] at hhit
    have hpaths :
        (paths.map (List.filterMap getLink)).flatten =
        (paths.map (List.filterMap hitTime)).flatMap links := by
      rw [List.flatMap_def,List.map_map]
      congr 1
      apply List.map_congr_left
      intro path hpath
      exact (route (hr _ hpath) rfl (ok path hpath)).2.2.2
    rw [hpaths] at hhit
    exact ⟨_,hfree.trans (hhit.append_right _)⟩

end FlowLink
