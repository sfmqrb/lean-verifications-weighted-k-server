import BypassModel

/-!
A bit receives a subsequence of the original requests. In the presence of
resets every such subsequence considered here includes all resets. The
proof cuts at actual reset times and merges subsequences by Boolean union.
No partition, timing or accounting assumptions are needed.
-/
noncomputable section
namespace Online.By
variable {X T : Type} {d : X → X → ℝ} {b : T → X} {z : X} {p q : T → Bool} {ts : List T}

def freeLen (d : X → X → ℝ) : List X → ℝ
  | [] => 0
  | x::xs => walk d x xs

def take (b : T → X) (p : T → Bool) (ts : List T) := (ts.filter p).map b

def Pattern (b : T → X) (z : X) (ts : List T) :=
  ts.Chain' (fun s t => b s = z ∨ b t = z ∨ b s = b t)

def Forced (b : T → X) (z : X) (p : T → Bool) (ts : List T) :=
  ∀ i ∈ ts, b i = z → p i = true

def joinB (p q : T → Bool) (i : T) := p i || q i

theorem Forced.join (hp : Forced b z p ts) (q : T → Bool) : Forced b z (joinB p q) ts := by
  intro i hi e
  simp [joinB,hp i hi e]

theorem firstReset (b : T → X) (z : X) (ts : List T) :
    (∀ i ∈ ts, b i ≠ z) ∨ ∃ u i v, ts = u ++ i :: v ∧ b i = z ∧ ∀ j ∈ u, b j ≠ z := by
  induction ts with
  | nil => exact .inl (by simp)
  | cons t ts ih =>
    by_cases ht : b t = z
    · exact .inr ⟨[],t,ts,rfl,ht,by simp⟩
    rcases ih with h|⟨u,i,v,rfl,eq,left⟩
    · exact .inl (by simpa using And.intro ht h)
    · exact .inr ⟨t::u,i,v,rfl,eq,by simpa using And.intro ht left⟩

theorem flat (chain : Pattern b z ts) (none : ∀ i ∈ ts, b i ≠ z) :
    ∃ y, ∀ i ∈ ts, b i = y := by
  induction ts with
  | nil => exact ⟨z,by simp⟩
  | cons t ts ih =>
    refine ⟨b t,?_⟩
    cases ts with
    | nil => simp
    | cons u us =>
      obtain ⟨y,hy⟩ := ih chain.tail (fun i hi => none i (by simp [hi]))
      have e : b t = b u := (chain.rel_head.resolve_left (none t (by simp))).resolve_left
        (none u (by simp))
      have eq := e.trans (hy u (by simp))
      exact fun i hi => (List.mem_cons.mp hi).elim (fun h => by rw [h])
        (fun h => (hy i h).trans eq.symm)

theorem walk_split (d : X → X → ℝ) (x z : X) (u v : List X) :
    walk d x (u ++ z :: v) = walk d x (u ++ [z]) + walk d z v := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons i u ih => simp only [List.cons_append,walk,ih,add_assoc]

theorem free_split (d : X → X → ℝ) (z : X) (u v : List X) :
    freeLen d (u ++ z :: v) = freeLen d (u ++ [z]) + walk d z v := by
  cases u with
  | nil => simp [freeLen,walk]
  | cons i u => exact walk_split d i z u v

theorem constantWalk (metric : Phase.DistLaws d) (y : X) (u v : List X) (h : ∀ i ∈ u, i = y) :
    walk d y (u ++ v) = walk d y v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append,walk,h i (by simp),metric.zero,zero_add]
    exact ih (fun j hj => h j (by simp [hj]))

theorem free_constant (metric : Phase.DistLaws d) {y : X} (h : ∀ i ∈ ts, b i = y)
    (p : T → Bool) : freeLen d (take b p ts) = 0 := by
  have hh : ∀ i ∈ take b p ts, i = y := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h j (List.mem_filter.mp hj).1
  generalize take b p ts = u at *
  cases u with
  | nil => rfl
  | cons x xs =>
    rw [freeLen,hh x (by simp),← List.append_nil xs,constantWalk metric y xs [] (fun i h => hh i (by simp [h]))]
    rfl

private theorem piece (metric : Phase.DistLaws d) {y : X} (h : ∀ i ∈ ts, b i = y)
    (p : T → Bool) (x z : X) :
    if ∃ i ∈ ts, p i = true then
      (∀ v, walk d x (take b p ts ++ v) = d x y + walk d y v) ∧
        freeLen d (take b p ts ++ [z]) = d y z
    else take b p ts = [] := by
  have hh : ∀ i ∈ take b p ts, i = y := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h j (List.mem_filter.mp hj).1
  split
  · next e =>
      obtain ⟨j,hj,hp⟩ := e
      have mem : b j ∈ take b p ts := List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,hp⟩,rfl⟩
      generalize take b p ts = u at *
      cases u with
      | nil => cases mem
      | cons a v =>
        have const := constantWalk metric y v
        have eq := fun t => const t (fun i hi => hh i (by simp [hi]))
        simp only [List.cons_append,freeLen,walk,hh a (by simp),eq,add_zero,and_self,implies_true]
  · next e =>
      have f : ts.filter p = [] := List.filter_eq_nil_iff.mpr (fun i hi hpi => e ⟨i,hi,hpi⟩)
      simp [take,f]

private theorem join_test (p q : T → Bool) (ts : List T) :
    (∃ i ∈ ts, joinB p q i = true) ↔ (∃ i ∈ ts, p i = true) ∨ ∃ i ∈ ts, q i = true := by
  simp only [joinB,Bool.or_eq_true]
  constructor
  · rintro ⟨i,hi,h|h⟩
    · exact .inl ⟨i,hi,h⟩
    · exact .inr ⟨i,hi,h⟩
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨i,hi,.inl h⟩
    · exact ⟨i,hi,.inr h⟩

private theorem piece_merge (metric : Phase.DistLaws d) {y : X} (h : ∀ i ∈ ts, b i = y)
    (p q : T → Bool) (x z : X) (v : List X) :
    walk d z (take b (joinB p q) ts ++ v) ≤ walk d z (take b p ts ++ v) +
        walk d z (take b q ts ++ v) ∧
    freeLen d (take b (joinB p q) ts ++ [z]) ≤
      freeLen d (take b p ts ++ [z]) + freeLen d (take b q ts ++ [z]) ∧
    walk d x (take b (joinB p q) ts ++ [z]) ≤
      walk d x (take b p ts ++ [z]) + 2*freeLen d (take b q ts ++ [z]) := by
  have a := piece metric h p x z
  have b₁ := piece metric h q x z
  have c := piece metric h (joinB p q) x z
  have e := piece metric h p z z
  have f := piece metric h q z z
  have g := piece metric h (joinB p q) z z
  by_cases hp : ∃ i ∈ ts, p i = true <;> by_cases hq : ∃ i ∈ ts, q i = true <;>
    simp only [join_test,hp,hq,or_true,true_or,or_false,false_or,if_true,if_false] at a b₁ c e f g <;>
    simp only [a,b₁,c,e,f,g,List.nil_append,show freeLen d [z] = 0 from rfl,walk] <;>
      constructor <;> try constructor
  all_goals linarith only [metric.nn y z, metric.nn z y,metric.tri x z y,metric.sym y z,
    walk_nonneg metric y v,walk_nonneg metric z v]

private theorem take_split {u v : List T} {i : T} (h : Forced b z p (u ++ i::v)) (eq : b i = z) :
    take b p (u ++ i::v) = take b p u ++ z :: take b p v := by
  simp only [take,List.filter_append,List.filter_cons,h i (by simp) eq,if_true,
    List.map_append,List.map_cons,eq]

private theorem merge_tail (metric : Phase.DistLaws d) (h : Pattern b z ts)
    (hp : Forced b z p ts) (hq : Forced b z q ts) :
    walk d z (take b (joinB p q) ts) ≤ walk d z (take b p ts) + walk d z (take b q ts) := by
  suffices ∀ n, ts.length < n → walk d z (take b (joinB p q) ts) ≤
      walk d z (take b p ts) + walk d z (take b q ts) from this (ts.length+1) (by omega)
  intro n
  induction n generalizing ts with
  | zero => intro hl; omega
  | succ n ih =>
    intro hl
    rcases firstReset b z ts with none|⟨u,i,v,rfl,e,none⟩
    · obtain ⟨y,hy⟩ := flat h none
      simpa using (piece_merge metric hy p q z z []).1
    obtain ⟨y,hy⟩ := flat (z:=z) h.left_of_append none
    have tail := ih (ts:=v) h.right_of_append.tail
      (fun j hj => hp j (by simp [hj])) (fun j hj => hq j (by simp [hj])) (by simp at hl; omega)
    rw [take_split (hp.join q) e,take_split hp e,take_split hq e,
      walk_split d z z (take b (joinB p q) u) (take b (joinB p q) v),
      walk_split d z z (take b p u) (take b p v),walk_split d z z (take b q u) (take b q v)]
    linarith only [(piece_merge metric hy p q z z [z]).1, tail]

/-- Free-start union and overlay from an arbitrary fixed initial point.
An overlay may be used only when at least one reset is present. -/
theorem merge (metric : Phase.DistLaws d) (h : Pattern b z ts)
    (hp : Forced b z p ts) (hq : Forced b z q ts) (reset : ∃ i ∈ ts, b i = z) :
    freeLen d (take b (joinB p q) ts) ≤ freeLen d (take b p ts) + freeLen d (take b q ts) ∧
    ∀ x, walk d x (take b (joinB p q) ts) ≤ walk d x (take b p ts) +
      2 * freeLen d (take b q ts) := by
  rcases firstReset b z ts with none|⟨u,i,v,rfl,e,none⟩
  · obtain ⟨i,hi,a⟩ := reset; exact (none i hi a).elim
  obtain ⟨y,hy⟩ := flat (z:=z) h.left_of_append none
  have tail := merge_tail (ts:=v) (z:=z) (b:=b) (p:=p) (q:=q) metric h.right_of_append.tail
    (fun j hj => hp j (by simp [hj])) (fun j hj => hq j (by simp [hj]))
  rw [take_split (hp.join q) e,take_split hp e,take_split hq e,
    free_split d z (take b (joinB p q) u) (take b (joinB p q) v),
    free_split d z (take b p u) (take b p v),free_split d z (take b q u) (take b q v)]
  constructor
  · linarith only [(piece_merge metric hy p q z z [z]).2.1,tail]
  · intro x
    rw [walk_split d x z (take b (joinB p q) u) (take b (joinB p q) v),
      walk_split d x z (take b p u) (take b p v)]
    linarith only [(piece_merge metric hy p q x z [z]).2.2,tail,walk_nonneg metric z (take b q v)]

end Online.By
