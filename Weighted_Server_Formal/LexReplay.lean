import LexJump
import OnlinePhase

/-!
Remark 2.3 for entire prefix strategies. Replay the phase machine with
the canonical lexicographic jump. The state retains the phase start,
the requests since that start, and extra proof data for accounting.
The latter can depend on unrevealed distances. Neither the phase decisions
nor the played states can do so if the underlying copy is local.
-/
noncomputable section
namespace Online.LexJump
open Phase
open Restart
open scoped Classical
variable {I R : Type} {X : I → Type} {U : R → Names X} {O x : State X}
  {d e : Space X} {rs ts : List R} {L : Names X} {ok : List R → Prop}
  {A B : State X → Strategy R (State X)} {l γ α β c : Scale ℝ} {k : ℕ}

abbrev serves (U : R → Names X) (r : R) := productHit (U r)

/-- Locality for two runs, allowing arbitrary variation of unobserved
distances. Use identical metrics and copies to obtain the one-run claim. -/
def Local (U : R → Names X) (ok : List R → Prop) (d e : Space X)
    (A B : State X → Strategy R (State X)) :=
  ∀ x rs, ok rs → Agree (known U x rs) d e →
    InGrid (known U x rs) (A x rs) ∧ A x rs = B x rs

theorem subset_known (hx : InGrid L x) (h : ∀ r ∈ rs, ∀ i, U r i ⊆ L i) :
    ∀ i, known U x rs i ⊆ L i := by
  intro i y hy
  rcases List.mem_cons.mp hy with rfl|h'
  · exact hx i
  · obtain ⟨r,hr,hy⟩ := List.mem_flatMap.mp h'
    exact h r hr i hy

theorem named_known (U : R → Names X) (O : State X) (rs : List R) :
    ∀ r ∈ rs, ∀ i, U r i ⊆ known U O rs i :=
  fun r hr _ _ ha => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,ha⟩)

theorem agree_sub {K : Names X} (h : ∀ i, K i ⊆ L i) (same : Agree L d e) :
    Agree K d e := fun i _ ha _ hb => same i _ (h i ha) _ (h i hb)

theorem grid_sub {K : Names X} (h : ∀ i, K i ⊆ L i) (hx : InGrid K x) :
    InGrid L x := fun i => h i (hx i)

private theorem copy_at (locality : Local U ok d e A B)
    (same : Agree L d e) (hx : InGrid L x)
    (h : ∀ r ∈ rs, ∀ i, U r i ⊆ L i) (valid : ok rs) :
    InGrid L (A x rs) ∧ A x rs = B x rs := by
  have sub := subset_known hx h
  obtain ⟨pt,eq⟩ := locality x rs valid (agree_sub sub same)
  exact ⟨grid_sub sub pt,eq⟩

variable [Fintype I]

private theorem copy_cost (closed : Closed ok) (locality : Local U ok d e A B)
    (same : Agree L d e) (hx : InGrid L x)
    (h : ∀ r ∈ rs, ∀ i, U r i ⊆ L i) (valid : ok rs) :
    cost (productDist d) (A x) rs = cost (productDist e) (B x) rs := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    have h' : ∀ s ∈ rs, ∀ i, U s i ⊆ L i := fun s hs => h s (List.mem_append_left _ hs)
    have old := (closed.2 _ _ valid).1
    obtain ⟨hx',e'⟩ := copy_at locality same hx h' old
    obtain ⟨hx'',e''⟩ := copy_at locality same hx h valid
    rw [cost_snoc,cost_snoc,ih h' old,same.dist hx' hx'',e',e'']

def optimum (U : R → Names X) (d : Space X) (x : State X) (rs : List R) : ℝ :=
  Classical.epsilon (Opt (productDist d) x (rs.map (serves U)))

def work (U : R → Names X) (d : Space X) (x : State X) (rs : List R) : State X → ℝ :=
  Classical.epsilon (Work (productDist d) x (rs.map (serves U)))

private theorem opt_spec (reg : Regular (productDist d) (serves U) ok)
    (valid : ok rs) (x : State X) :
    Opt (productDist d) x (rs.map (serves U)) (optimum U d x rs) :=
  Classical.epsilon_spec (reg x _ valid).1

private theorem work_spec (reg : Regular (productDist d) (serves U) ok)
    (valid : ok rs) (x : State X) :
    Work (productDist d) x (rs.map (serves U)) (work U d x rs) := by
  obtain ⟨f,h,_⟩ := (reg x _ valid).2.2
  exact Classical.epsilon_spec (show ∃ g, Work (productDist d) x (rs.map (serves U)) g from ⟨f,h⟩)

variable [LinearOrder I]

def next (U : R → Names X) (d : Space X) (O : State X) (l γ : Scale ℝ)
    (A : State X → Strategy R (State X)) (s : Memory R (State X)) (r : R) :=
  let phase := s.block ++ [r]
  let full := (s.old ++ s.block) ++ [r]
  let g := work U d O full
  if cost (productDist d) (A s.key.start) phase ≤ γ (optimum U d s.key.start phase)
  then extend s r
  else reset (productDist d) (serves U) A s r (jump U O full d l g (point A s)) g

def run (U : R → Names X) (d : Space X) (O : State X) (l γ : Scale ℝ)
    (A : State X → Strategy R (State X)) (rs : List R) :=
  rs.foldl (next U d O l γ A) ⟨⟨O,[],work U d O []⟩,[],[],0⟩

theorem run_snoc (r : R) :
    run U d O l γ A (rs ++ [r]) = next U d O l γ A (run U d O l γ A rs) r := by
  simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem decomp : rs = (run U d O l γ A rs).old ++ (run U d O l γ A rs).block := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [run_snoc]
    unfold next
    dsimp only
    split <;> simp only [extend,reset,List.append_nil,←List.append_assoc,←ih]

private theorem replay (m : ∀ i, DistLaws (d i)) (n : ∀ i, DistLaws (e i))
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i)
    (locality : Local U ok d e A B)
    (same : Agree (known U O rs) d e) (valid : ok rs) (l γ : Scale ℝ) :
    let s := run U d O l γ A rs
    let t := run U e O l γ B rs
    InGrid (known U O rs) s.key.start ∧ s.key.start = t.key.start ∧
      s.old = t.old ∧ s.block = t.block := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨origin _ _ _,rfl,rfl,rfl⟩
  | append_singleton rs r ih =>
    let L := known U O (rs ++ [r])
    let s := run U d O l γ A rs
    let t := run U e O l γ B rs
    have sub : ∀ i, known U O rs i ⊆ L i := subset_known (origin _ _ _)
      (fun a ha => named_known _ _ _ a (List.mem_append_left _ ha))
    obtain ⟨hs,starts,old,blocks⟩ := ih (agree_sub sub same) (closed.2 _ _ valid).1
    change s.key.start = t.key.start at starts
    change s.old = t.old at old
    change s.block = t.block at blocks
    have hx : InGrid L s.key.start := grid_sub sub hs
    have dec : rs = s.old ++ s.block := decomp
    have dec' : rs ++ [r] = s.old ++ (s.block ++ [r]) := by rw [dec,List.append_assoc]
    have legal : ok (s.block ++ [r]) := (closed.2 s.old _ (dec' ▸ valid)).2
    have ins : ∀ a ∈ s.block ++ [r], ∀ i, U a i ⊆ L i := by
      intro a ha
      apply named_known
      rw [dec']
      exact List.mem_append_right _ ha
    have atOld := copy_at locality same hx
      (fun a ha => ins a (List.mem_append_left _ ha)) (closed.2 _ _ legal).1
    have pay := copy_cost closed locality same hx ins legal
    have cover : Covers L ((s.block ++ [r]).map (serves U)) := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact ⟨U a,rfl,ins a ha⟩
    have reg := product_regular m named
    have reg' := product_regular n named
    have peq := opt_eq m n same cover hx (opt_spec reg legal _) (opt_spec reg' legal _)
    have jeq := jump_eq m n same atOld.1 (work_spec reg valid O) (work_spec reg' valid O) l
    change InGrid L (run U d O l γ A (rs ++ [r])).key.start ∧ _
    rw [run_snoc,run_snoc]
    change InGrid L (next U d O l γ A s r).key.start ∧
      (next U d O l γ A s r).key.start = (next U e O l γ B t r).key.start ∧
      (next U d O l γ A s r).old = (next U e O l γ B t r).old ∧
      (next U d O l γ A s r).block = (next U e O l γ B t r).block
    simp only [next,point,←starts,←old,←blocks,←dec,←pay,←peq,←atOld.2,←jeq]
    split
    · exact ⟨hx,starts,old,congrArg (· ++ [r]) blocks⟩
    · simp only [reset,←old,←blocks,←dec,and_true]
      exact jump_first.1

/-- Remark 2.3. For every legal prefix, first-appearance lexicographic
tie-breaking gives the *same* output under any variation of unrevealed
distances, and every coordinate of that output is revealed. -/
theorem remark_2_3 (m : ∀ i, DistLaws (d i)) (n : ∀ i, DistLaws (e i))
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i)
    (locality : Local U ok d e A B) (l γ : Scale ℝ) :
    Local U ok d e (fun O => point A ∘ run U d O l γ A)
      (fun O => point B ∘ run U e O l γ B) := by
  intro O rs valid same
  obtain ⟨hs,starts,_,blocks⟩ := replay m n closed named locality same valid l γ
  have dec := decomp (U:=U) (d:=d) (O:=O) (l:=l) (γ:=γ) (A:=A) (rs:=rs)
  have legal := (closed.2 _ _ (dec ▸ valid)).2
  have seen := copy_at locality same hs (fun a ha => named_known _ _ _ a
    (by rw [dec]; exact List.mem_append_right _ ha)) legal
  simp only [Function.comp_apply,point,←starts,←blocks]
  exact seen


open Phase.History (Key Frame Based Paid Past)

omit [LinearOrder I] in
private theorem supports (reg : Regular (productDist d) (serves U) ok)
    (valid : ok rs) (x : State X) :
    Based (productDist d) x ⟨x,rs.map (serves U),work U d x rs⟩ := by
  obtain ⟨g,hg,s,j,h,_⟩ := (reg x _ valid).2.2
  have hw := work_spec reg valid x
  have eq : work U d x rs = g := funext (fun y =>
    le_antisymm ((hw y).2 _ (hg y).1) ((hg y).2 _ (hw y).1))
  rw [eq]
  exact ⟨hg,s,j,h⟩

private theorem idle {S : Type} {D : S → S → ℝ} (metric : DistLaws D)
    (γ : Scale ℝ) (y : S) (B : Strategy R S) :
    ∃ p, Opt D y [] p ∧ cost D B [] ≤ γ p := by
  refine ⟨0,⟨⟨y,Path.idle y⟩,fun z _ h => (metric.nn y z).trans (h.direct metric)⟩,?_⟩
  rw [cost_nil,γ.zero]

private theorem mono {S : Type} {D : S → S → ℝ} (metric : DistLaws D)
    {hit : R → S → Prop} {p P : ℝ} {x : S} {u : List R} {r : R}
    (old : Opt D x (u.map hit) p) (full : Opt D x ((u ++ [r]).map hit) P) : p ≤ P := by
  obtain ⟨z,path⟩ := full.1
  obtain ⟨y,q,e,h,k,s⟩ := path.split_aux (u.map hit) ([r].map hit) List.map_append
  rw [← s]
  exact (old.2 y q h).trans (le_add_of_nonneg_right ((metric.nn y z).trans (k.direct metric)))

private theorem step (m : ∀ i, DistLaws (d i))
    (sep : ∀ x y, productDist d x y = 0 → x = y)
    (closed : Closed ok) (reg : Regular (productDist d) (serves U) ok)
    (laws : Laws α β l) (copy : Copy (productDist d) (serves U) ok c k A)
    (r : R) (s : Memory R (State X)) (valid : ok (rs ++ [r]))
    (safe : Safe (productDist d) (serves U) O l c γ k A rs s) :
    let t := next U d O l γ A s r
    Rule (productDist d) (serves U) O l γ A s r t ∧ serves U r (point A t) ∧
    Safe (productDist d) (serves U) O l c γ k A (rs ++ [r]) t ∧
    charge (productDist d) A t = charge (productDist d) A s +
      productDist d (point A s) (point A t) := by
  have all := valid
  rw [safe.decomp] at all
  have sub : ok (s.block ++ [r]) := (closed.2 s.old _ (by rwa [←List.append_assoc])).2
  let P := optimum U d s.key.start (s.block ++ [r])
  have hP := opt_spec reg sub s.key.start
  have metric := productMetric m
  obtain ⟨w,hw⟩ := (reg s.key.start _ sub).2.1
  dsimp only [next]
  split
  · rename_i h
    refine ⟨⟨P,hP,.inl ⟨h,rfl⟩⟩,(copy _).1.2 _ _ sub,?_,?_⟩
    · exact ⟨by rw [safe.decomp,List.append_assoc]; rfl,safe.pref,safe.based,safe.past,P,hP,h⟩
    · simp only [point,charge,extend,cost_snoc,add_assoc]
  · rename_i h
    let full := s.old ++ s.block ++ [r]
    let f := work U d O full
    let y := jump U O full d l f (point A s)
    have hf := work_spec reg all O
    have spec := jump_spec m sep laws hf (point A s)
    have hy : serves U r y := spec.2.1 _ (by
      simp only [List.map_append,List.map_cons,List.map_nil,List.getLast?_concat])
    have minimal := spec.2.2.1
    let t := reset (productDist d) (serves U) A s r y f
    let u : Frame (State X) ℝ :=
      ⟨(s.block ++ [r]).map (serves U),P,cost (productDist d) (A s.key.start) (s.block ++ [r]),
       cost (productDist d) (A s.key.start) s.block,point A s,w⟩
    have hpos : point A t = y := (copy y).1.1
    have done : History.Closed (productDist d) O l c γ k s.key u t.key := by
      obtain ⟨p,hp,accepted⟩ := safe.current
      have reaches := cost_direct metric (A s.key.start) s.block
      rw [(copy _).1.1] at reaches
      refine ⟨safe.based,⟨hP,accepted.trans (γ.mono (mono metric hp hP))⟩,?_,hw,
        le_of_not_ge h, (copy _).2 _ sub _ _ hP hw, reaches,minimal⟩
      simp only [t,reset,u,safe.pref,List.append_assoc,List.map_append]
    refine ⟨⟨P,hP,.inr ⟨lt_of_not_ge h,y,f,hf,hy,minimal,rfl⟩⟩,?_,?_,?_⟩
    · exact hpos.symm ▸ hy
    · refine ⟨?_,rfl,⟨hf,(supports reg all O).supports⟩,safe.past.push done,idle metric γ y (A y)⟩
      simp only [reset,safe.decomp,List.append_nil]
    · change charge (productDist d) A s + productDist d (point A s) y +
        cost (productDist d) (A y) [] = _ + productDist d (point A s) (point A t)
      rw [hpos,cost_nil,add_zero]

/-- This exact lexicographic replay implements the strict transformation's
transition rule, and carries its complete phase accounting invariant. -/
theorem run_correct (m : ∀ i, DistLaws (d i))
    (sep : ∀ x y, productDist d x y = 0 → x = y)
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i)
    (laws : Laws α β l) (copy : Copy (productDist d) (serves U) ok c k A)
    (O : State X) (γ : Scale ℝ) :
    let M := run U d O l γ A
    Valid (serves U) ok O (point A ∘ M) ∧
    (∀ rs r, ok (rs ++ [r]) → Rule (productDist d) (serves U) O l γ A (M rs) r (M (rs ++ [r]))) ∧
    (∀ rs, ok rs → Safe (productDist d) (serves U) O l c γ k A rs (M rs) ∧
      cost (productDist d) (point A ∘ M) rs = charge (productDist d) A (M rs)) := by
  let M := run U d O l γ A
  have reg := product_regular m named
  have inv (rs : List R) (valid : ok rs) :
      Safe (productDist d) (serves U) O l c γ k A rs (M rs) ∧
      cost (productDist d) (point A ∘ M) rs = charge (productDist d) A (M rs) := by
    induction rs using List.reverseRecOn with
    | nil =>
      refine ⟨⟨rfl,rfl,supports reg closed.1 O,Past.initial rfl rfl,
        idle (productMetric m) γ O (A O)⟩,?_⟩
      change 0 = 0 + (0 : ℝ)
      rw [zero_add]
    | append_singleton rs r ih =>
      obtain ⟨safe,paid⟩ := ih (closed.2 _ _ valid).1
      obtain ⟨_,_,safe',total⟩ := step m sep closed reg laws copy r (M rs) valid safe
      rw [cost_snoc,paid]
      simp only [Function.comp_apply,M,run_snoc]
      exact ⟨safe',total.symm⟩
  refine ⟨⟨(copy O).1.1,?_⟩,?_,inv⟩
  · intro rs r valid
    rw [Function.comp_apply,run_snoc]
    exact (step m sep closed reg laws copy r (M rs) valid (inv _ (closed.2 _ _ valid).1).1).2.1
  · intro rs r valid
    rw [run_snoc]
    exact (step m sep closed reg laws copy r (M rs) valid (inv _ (closed.2 _ _ valid).1).1).1

end Online.LexJump
