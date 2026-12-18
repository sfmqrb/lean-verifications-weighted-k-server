import Model

/-!
# Online doubling

A deterministic history-to-state transformation for Lemma 2.4.
The proof tracks the cost of completed phases separately from the active
candidate's cost. There is no bound on the number of phases. The first
phase with budget zero is explicit, including the case of zero optimum.
-/

namespace OnlineDoubling

section Paths
variable {S C : Type} [Phase.Cost C] {d : S → S → C}
variable {O z : S} {rs us : List (S → Prop)} {D T : C}

/-- Removing service events from a path can keep the entire movement schedule. -/
theorem restrictPath (p : Phase.Path d O rs z D) (h : us.Sublist rs) :
    Phase.Path d O us z D := by
  induction p generalizing us with
  | idle x =>
    cases h
    exact .idle _
  | move _ ih => exact .move (ih h)
  | hit a _ ih =>
    cases h with
    | cons _ m => exact ih m
    | cons₂ _ m => exact .hit a (ih m)

/-- All subwords use the original initial state. -/
theorem optMono (r : Phase.Opt d O rs D) (u : Phase.Opt d O us T)
    (h : us.Sublist rs) : T ≤ D := by
  obtain ⟨x,p⟩ := r.1
  exact u.2 x _ (restrictPath p h)

theorem optNN (m : Phase.DistLaws d) (r : Phase.Opt d O rs D) : 0 ≤ D := by
  obtain ⟨x,p⟩ := r.1
  exact Phase.Cost.trans (m.nn O x) (p.direct m)

/-- Every request of a path has a witness within the total travel budget. -/
theorem witness (m : Phase.DistLaws d) (p : Phase.Path d O rs z D)
    {r : S → Prop} (member : r ∈ rs) : ∃ y, r y ∧ d O y ≤ D := by
  induction p with
  | idle => cases member
  | @move x y z ts u _ ih =>
    obtain ⟨w,hw,hd⟩ := ih member
    exact ⟨w,hw,Phase.Cost.trans (m.tri x y w)
      (Phase.Cost.add_le (Phase.Cost.refl _) hd)⟩
  | @hit x z ts a u hx path ih =>
    rcases List.mem_cons.mp member with e|mem
    · subst r
      exact ⟨x,hx,Phase.Cost.trans (m.zero x ▸ Phase.Cost.refl (d x x))
        (Phase.Cost.trans (m.nn x z) (path.direct m))⟩
    · exact ih mem

end Paths
noncomputable section
open Online

variable {R S : Type} {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}
variable {O : S} {p β : List R → ℝ} {a b : ℝ}

theorem snocInduction {P : List R → Prop} (hn : P []) (hs : ∀ t r, P t → P (t ++ [r]))
    (rs : List R) : P rs := by
  suffices h : ∀ l : List R, P l.reverse by simpa using h rs.reverse
  intro l
  induction l with
  | nil => exact hn
  | cons r t ih => rw [List.reverse_cons]; exact hs _ r ih

/-- A value function is used only on admissible words. -/
def Values (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop)
    (O : S) (p : List R → ℝ) :=
  ∀ t, ok t → Phase.Opt d O (t.map hit) (p t)

theorem partPrices (closed : Closed ok) (opt : Values d hit ok O p) (u v : List R)
    (huv : ok (u ++ v)) : p u ≤ p (u ++ v) ∧ p v ≤ p (u ++ v) := by
  obtain ⟨hu,hv⟩ := closed.2 u v huv
  have full := opt _ huv
  rw [List.map_append] at full
  exact ⟨optMono full (opt _ hu) (List.sublist_append_left _ _),
    optMono full (opt _ hv) (List.sublist_append_right _ _)⟩

/-- A strategy in this family only has to serve when the segment meets its budget. -/
structure Good (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop)
    (O : S) (p β : List R → ℝ) (a b B : ℝ) (A : Strategy R S) : Prop where
  start : A [] = O
  legal : ∀ t r, ok (t ++ [r]) → p (t ++ [r]) ≤ B → hit r (A (t ++ [r]))
  charge : ∀ t, ok t → p t ≤ B → cost d A t ≤ a*B + b*β t

/-- This covers pseudometrics as well. In a genuine metric the only possible
answer to a zero-cost request is the initial state. -/
theorem zeroBudget (metric : Phase.DistLaws d) (closed : Closed ok)
    (opt : Values d hit ok O p) (hb : 0 ≤ b) (nn : ∀ t, ok t → 0 ≤ β t) :
    ∃ A, Good d hit ok O p β a b 0 A := by
  classical
  let chooseAt (r : R) : S :=
    if h : ∃ y, hit r y ∧ d O y ≤ 0 then h.choose else O
  let A : Strategy R S := fun t => (t.getLast?.map chooseAt).getD O
  have start : A [] = O := rfl
  have serve (t : List R) (r : R) (ht : ok (t ++ [r])) (budget : p (t ++ [r]) ≤ 0) :
      hit r (A (t ++ [r])) ∧ d O (A (t ++ [r])) ≤ 0 := by
    obtain ⟨_,path⟩ := (opt _ ht).1
    obtain ⟨y,hy,dist⟩ := witness metric path (r := hit r) (by simp)
    have ex : ∃ y, hit r y ∧ d O y ≤ 0 := ⟨y,hy,le_trans dist budget⟩
    have eq : A (t ++ [r]) = chooseAt r := by simp [A,List.getLast?_append]
    rw [eq]
    dsimp only [chooseAt]
    rw [dif_pos ex]
    exact ex.choose_spec
  have free (t : List R) : ok t → p t ≤ 0 → cost d A t ≤ 0 := by
    induction t using snocInduction with
    | hn => intros; exact le_rfl
    | hs u r ih =>
      intro ht h
      have cut := ih (closed.2 _ _ ht).1 (le_trans (partPrices closed opt u [r] ht).1 h)
      have back := cost_direct metric A u
      rw [start,metric.sym O] at back
      have jump := metric.tri (A u) O (A (u ++ [r]))
      rw [cost_snoc]
      linarith only [cut,back,jump,(serve u r ht h).2]
  refine ⟨A,start,fun u r ht h => (serve u r ht h).1,?_⟩
  intro t ht h
  refine le_trans (free t ht h) ?_
  simpa using mul_nonneg hb (nn t ht)

/-- The algorithm stores its active budget and the prefix and active suffix. -/
structure State (R : Type) where
  old : List R
  active : List R
  B : ℝ

def step (p : List R → ℝ) (s : State R) (r : R) : State R :=
  if p (s.active ++ [r]) ≤ s.B then
    ⟨s.old, s.active ++ [r], s.B⟩
  else
    ⟨s.old ++ s.active, [r], max (2*s.B) (p [r])⟩

def run (p : List R → ℝ) (t : List R) : State R :=
  t.foldl (step p) ⟨[],[],0⟩

theorem run_snoc (p : List R → ℝ) (t : List R) (r : R) :
    run p (t ++ [r]) = step p (run p t) r := by
  simp [run,List.foldl_append]

def follow (p : List R → ℝ) (A : ℝ → Strategy R S) : Strategy R S :=
  fun t => A (run p t).B (run p t).active

/-- Only the charge to the completed phases is doubled on return. -/
structure Inv (d : S → S → ℝ) (p β : List R → ℝ) (a b : ℝ)
    (A : ℝ → Strategy R S) (t : List R) (s : State R) : Prop where
  split : s.old ++ s.active = t
  nn : 0 ≤ s.B
  cap : s.B ≤ 2 * p t
  within : p s.active ≤ s.B
  paid : cost d (follow p A) t ≤ 2*a*s.B + 2*b*β s.old + cost d (A s.B) s.active

variable {A : ℝ → Strategy R S}

/-- A continuation charges precisely the active copy's next move.
At a reset one can move to the next state via the initial point. -/
theorem invariant (metric : Phase.DistLaws d) (closed : Closed ok)
    (opt : Values d hit ok O p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nn : ∀ t, ok t → 0 ≤ β t) (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (good : ∀ B, 0 ≤ B → Good d hit ok O p β a b B (A B))
    (t : List R) : ok t → Inv d p β a b A t (run p t) := by
  induction t using List.reverseRecOn with
  | nil =>
    intro h
    have empty := opt [] h
    change Inv d p β a b A [] ⟨[],[],0⟩
    refine ⟨rfl,le_rfl,mul_nonneg (by norm_num) (optNN metric empty),
      empty.2 _ _ (.idle O),?_⟩
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb) (nn [] h)
  | append_singleton u r ih =>
    intro h
    obtain ⟨hu,hr⟩ := closed.2 u [r] h
    let s := run p u
    have prev : Inv d p β a b A u s := ih hu
    have rest : ok (s.old ++ (s.active ++ [r])) := by
      rw [← List.append_assoc,prev.split]
      exact h
    have inc : cost d (follow p A) (u ++ [r]) = cost d (follow p A) u +
        d (A s.B s.active) (A (step p s r).B (step p s r).active) := by
      rw [cost_snoc]
      change _ + d _ (A (run p (u ++ [r])).B (run p (u ++ [r])).active) = _
      rw [run_snoc]
      rfl
    rw [run_snoc]
    change Inv d p β a b A (u ++ [r]) (step p s r)
    obtain ⟨pu,pr⟩ := partPrices closed opt u [r] h
    by_cases test : p (s.active ++ [r]) ≤ s.B
    · rw [step,if_pos test] at inc ⊢
      refine ⟨by dsimp; rw [← List.append_assoc,prev.split],prev.nn,
        le_trans prev.cap (mul_le_mul_of_nonneg_left pu (by norm_num)),test,?_⟩
      dsimp only at inc ⊢
      rw [inc,cost_snoc,← add_assoc]
      exact add_le_add_right prev.paid _
    · rw [step,if_neg test] at inc ⊢
      let B' := max (2*s.B) (p [r])
      have grow : 2*s.B ≤ B' := le_max_left _ _
      have nn' : 0 ≤ B' := le_trans (mul_nonneg (by norm_num) prev.nn) grow
      have bind := (partPrices closed opt s.old (s.active ++ [r]) rest).2
      rw [← List.append_assoc,prev.split] at bind
      have limit : B' ≤ 2*p (u ++ [r]) := by
        apply max_le
        · exact mul_le_mul_of_nonneg_left (le_trans (le_of_not_ge test) bind) (by norm_num)
        · linarith only [pr,optNN metric (opt _ hr)]
      refine ⟨by dsimp; rw [prev.split],nn',limit,le_max_right _ _,?_⟩
      dsimp only at inc ⊢
      have old : ok (s.old ++ s.active) := by rw [prev.split]; exact hu
      have span := sup _ _ old
      rw [prev.split] at span
      have charge := (good _ prev.nn).charge _ (closed.2 _ _ old).2 prev.within
      have back := cost_direct metric (A s.B) s.active
      rw [(good _ prev.nn).start,metric.sym] at back
      have beginCost := cost_direct metric (A B') [r]
      rw [(good _ nn').start] at beginCost
      have jump := metric.tri (A s.B s.active) O (A B' [r])
      rw [inc,prev.split]
      change _ ≤ 2 * a * B' + 2 * b * β u + cost d (A B') [r]
      linarith only [prev.paid,back,jump,beginCost,charge,mul_le_mul_of_nonneg_left grow ha,
        mul_le_mul_of_nonneg_left span hb]

theorem follow_valid (closed : Closed ok)
    (good : ∀ B, 0 ≤ B → Good d hit ok O p β a b B (A B))
    (track : ∀ t, ok t → Inv d p β a b A t (run p t)) :
    Valid hit ok O (follow p A) := by
  refine ⟨(good 0 le_rfl).start,?_⟩
  intro u r h
  let s := run p (u ++ [r])
  have prev : Inv d p β a b A (u ++ [r]) s := track _ h
  have hs : ok (s.old ++ s.active) := by rw [prev.split]; exact h
  have last : ∃ v, s.active = v ++ [r] := by
    dsimp only [s]
    rw [run_snoc,step]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨[],rfl⟩
  obtain ⟨v,hv⟩ := last
  change hit r (A s.B s.active)
  rw [hv]
  exact (good _ prev.nn).legal v r (hv ▸ (closed.2 _ _ hs).2) (hv ▸ prev.within)

theorem follow_cost (closed : Closed ok)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nn : ∀ t, ok t → 0 ≤ β t) (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (good : ∀ B, 0 ≤ B → Good d hit ok O p β a b B (A B))
    {t : List R} (h : ok t) (prev : Inv d p β a b A t (run p t)) :
    cost d (follow p A) t ≤ 6*a*p t + 2*b*β t := by
  let s := run p t
  have hs : ok (s.old ++ s.active) := by rw [prev.split]; exact h
  have span := sup _ _ hs
  rw [prev.split] at span
  have tail := (closed.2 _ _ hs).2
  have price := (good _ prev.nn).charge _ tail prev.within
  linarith only [prev.paid,price,mul_le_mul_of_nonneg_left prev.cap ha,
    mul_le_mul_of_nonneg_left span hb,mul_nonneg hb (nn _ tail)]

end
end OnlineDoubling

namespace Online
open OnlineDoubling
variable {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}

/-- A budgeted algorithm may be partial outside its promise. -/
def ByBudget (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop)
    (O : S) (β : List R → ℝ) (a b : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ A : Strategy R S,
    Valid hit (fun t => ok t ∧ ∃ D, Phase.Opt d O (t.map hit) D ∧ D ≤ B) O A ∧
    ∀ t, ok t → ∀ D, Phase.Opt d O (t.map hit) D → D ≤ B → cost d A t ≤ a*B + b*β t

/-- Avoiding a charge for the last return improves 8 to 6. Only ordinary
optima from the specified start need to exist. -/
theorem doubling_six_of_opt (metric : Phase.DistLaws d) (closed : Closed ok)
    (O : S) (optima : ∀ t, ok t → ∃ P, Phase.Opt d O (t.map hit) P)
    (β : List R → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (nn : ∀ t, ok t → 0 ≤ β t)
    (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (budget : ByBudget d hit ok O β a b) :
    ∃ A : Strategy R S, Valid hit ok O A ∧
      ∀ t, ok t → ∀ D, Phase.Opt d O (t.map hit) D → cost d A t ≤ 6*a*D + 2*b*β t := by
  classical
  let p (t : List R) : ℝ := if h : ok t then (optima t h).choose else 0
  have opt : Values d hit ok O p := by
    intro t ht
    dsimp only [p]
    rw [dif_pos ht]
    exact (optima t ht).choose_spec
  have family : ∀ B, 0 ≤ B → ∃ A, Good d hit ok O p β a b B A := by
    intro B hB
    rcases hB.eq_or_lt with h|h
    · subst B
      exact zeroBudget metric closed opt hb nn
    obtain ⟨A,valid,charge⟩ := budget _ h
    refine ⟨A,valid.1,?_,?_⟩
    · exact fun t r ht h => valid.2 _ _ ⟨ht,p _,opt _ ht,h⟩
    · exact fun t ht h => charge t ht _ (opt _ ht) h
  let A : ℝ → Strategy R S := fun B => if h : 0 ≤ B then (family B h).choose else fun _ => O
  have good : ∀ B, 0 ≤ B → Good d hit ok O p β a b B (A B) := by
    intro B h
    dsimp only [A]
    rw [dif_pos h]
    exact (family B h).choose_spec
  have track := invariant metric closed opt ha hb nn sup good
  refine ⟨follow p A,follow_valid closed good track,?_⟩
  intro t ht D hD
  have eq : D = p t := le_antisymm (optMono (opt _ ht) hD (List.Sublist.refl _))
    (optMono hD (opt _ ht) (List.Sublist.refl _))
  rw [eq]
  exact follow_cost closed ha hb nn sup good ht (track _ ht)

theorem doubling_six (metric : Phase.DistLaws d) (closed : Closed ok)
    (reg : Regular d hit ok) (O : S) (β : List R → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (nn : ∀ t, ok t → 0 ≤ β t)
    (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (budget : ByBudget d hit ok O β a b) :
    ∃ A : Strategy R S, Valid hit ok O A ∧
      ∀ t, ok t → ∀ D, Phase.Opt d O (t.map hit) D → cost d A t ≤ 6*a*D + 2*b*β t :=
  doubling_six_of_opt metric closed O (fun t ht => (reg O t ht).1) β ha hb nn sup budget

/-- Lemma 2.4. No work functions or finite support assumptions are required. -/
theorem doubling_of_opt (metric : Phase.DistLaws d) (closed : Closed ok)
    (O : S) (optima : ∀ t, ok t → ∃ P, Phase.Opt d O (t.map hit) P)
    (β : List R → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (nn : ∀ t, ok t → 0 ≤ β t)
    (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (budget : ByBudget d hit ok O β a b) :
    ∃ A : Strategy R S, Valid hit ok O A ∧
      ∀ t, ok t → ∀ D, Phase.Opt d O (t.map hit) D → cost d A t ≤ 8*a*D + 2*b*β t := by
  obtain ⟨A,valid,bound⟩ := doubling_six_of_opt metric closed O optima β ha hb nn sup budget
  refine ⟨A,valid,?_⟩
  intro t ht D hD
  linarith only [bound _ ht D hD,mul_nonneg ha (optNN metric hD)]

/-- Lemma 2.4 for regular systems, with the paper's constants. -/
theorem doubling (metric : Phase.DistLaws d) (closed : Closed ok)
    (reg : Regular d hit ok) (O : S) (β : List R → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (nn : ∀ t, ok t → 0 ≤ β t)
    (sup : ∀ u v, ok (u ++ v) → β u + β v ≤ β (u ++ v))
    (budget : ByBudget d hit ok O β a b) :
    ∃ A : Strategy R S, Valid hit ok O A ∧
      ∀ t, ok t → ∀ D, Phase.Opt d O (t.map hit) D → cost d A t ≤ 8*a*D + 2*b*β t :=
  doubling_of_opt metric closed O (fun t ht => (reg O t ht).1) β ha hb nn sup budget

end Online
