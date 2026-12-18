import BypassFree
import TwoCompetitive
import OnlineCombine

/-!
Three online candidates, their comparison on every admissible prefix,
and the final transformation. The projection using the two slots filters
out resets, with its bit held at the centre from the first reset on.
-/
noncomputable section
namespace Online.By
variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
variable {rx : R → Option X} {ry : R → Option Y} {rb : R → Z} {z : Z}
open scoped Classical

abbrev PairInput (X Y : Type) := Option X × Option Y
abbrev Oracle (X Y : Type) := Strategy (PairInput X Y) (X × Y)

def Correct (dx : X → X → ℝ) (dy : Y → Y → ℝ) (O : X × Y) (A : Oracle X Y) :=
  Valid (Pair.hit Prod.fst Prod.snd) (named Prod.fst Prod.snd) O A ∧
  ∀ rs, named Prod.fst Prod.snd rs → ∀ D,
    Phase.Opt (Pair.dist dx dy) O (rs.map (Pair.hit Prod.fst Prod.snd)) D →
    cost (Pair.dist dx dy) A rs ≤ 44800 * D

theorem oracle (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (O : X × Y) :
    ∃ A, Correct dx dy O A :=
  two_competitive mx my named_closed (fun _ h => h) O

def project (rx : R → Option X) (ry : R → Option Y) (A : Oracle X Y) (rs : List R) :=
  A (rs.map (fun r => (rx r,ry r)))

def withSlots (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (O : State X Y Z) (H : Oracle X Y) (rs : List R) : State X Y Z :=
  (project rx ry H (rs.filter (fun r => decide (rb r ≠ z))),
    if ∀ i ∈ rs, rb i ≠ z then O.2 else z)

def candidates (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (O : State X Y Z) (F : Oracle X Z) (G : Oracle Y Z) (H : Oracle X Y)
    (i : Fin 3) : Strategy R (State X Y Z) :=
  if i = 0 then (fun u => ((u.1,O.1.2),u.2)) ∘ project rx (fun r => some (rb r)) F
  else if i = 1 then (fun u => ((O.1.1,u.1),u.2)) ∘ project ry (fun r => some (rb r)) G
  else withSlots rx ry rb z O H

def combined (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (O : State X Y Z) (F : Oracle X Z) (G : Oracle Y Z) (H : Oracle X Y) :=
  Combine.strategy (dist dx dy db) (candidates rx ry rb z O F G H) (fun _ => Legal rx ry rb z)
    (by decide)

private theorem candidate {S : Type} {d : S → S → ℝ} {hit : R → S → Prop}
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (rx : R → Option X) (ry : R → Option Y) {O : X × Y} {F : Oracle X Y}
    (ok : Correct dx dy O F)
    (f : X × Y → S) (iso : ∀ u v, d (f u) (f v) = Pair.dist dx dy u v)
    (cover : ∀ r u, Pair.hit rx ry r u → hit r (f u)) :
    let A := f ∘ project rx ry F
    Valid hit (named rx ry) (f O) A ∧
      ∀ ts r K, named rx ry (ts.map r) →
        feasible dx dy (rx ∘ r) (ry ∘ r) ts O K →
        cost d A (ts.map r) ≤ 44800 * K := by
  let pair := fun r => (rx r,ry r)
  have live (rs) (h : named rx ry rs) : named Prod.fst Prod.snd (rs.map pair) := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact h _ hr
  refine ⟨⟨congrArg f ok.1.1,?_⟩,?_⟩
  · intro rs r h
    have on := live _ h
    rw [List.map_append,List.map_singleton] at on
    simp only [project,Function.comp_apply,List.map_append,List.map_singleton]
    exact cover _ _ (ok.1.2 _ _ on)
  intro ts r K h served
  obtain ⟨e,T,path,hT⟩ := served
  have equal (rs) : cost d (f ∘ project rx ry F) rs =
      cost (Pair.dist dx dy) F (rs.map pair) := by
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      rw [cost_snoc,List.map_append,List.map_singleton,cost_snoc,ih,Function.comp_apply,
        Function.comp_apply,iso]
      simp only [project,List.map_append,List.map_singleton,pair]
  have path' : Phase.Path (Pair.dist dx dy) O
      (((ts.map r).map pair).map (Pair.hit Prod.fst Prod.snd)) e T := by
    rw [List.map_map,List.map_map]; exact path
  obtain ⟨p,hp⟩ := (Pair.regular mx my (ok:=named Prod.fst Prod.snd)
    (rx:=Prod.fst) (ry:=Prod.snd) (fun _ h => h) O _ (live _ h)).1
  rw [equal]
  exact (ok.2 _ (live _ h) _ hp).trans
    (mul_le_mul_of_nonneg_left ((hp.2 _ _ path').trans hT) (by norm_num))

private theorem bothSlots (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (rx : R → Option X) (ry : R → Option Y)
    (rb : R → Z) (z : Z) (O : State X Y Z) {H : Oracle X Y} (ok : Correct dx dy O.1 H) :
    let A := withSlots rx ry rb z O H
    Valid (hit rx ry rb) (Legal rx ry rb z) O A ∧
      ∀ ts r K, Legal rx ry rb z (ts.map r) → (∀ i ∈ ts, rb (r i) ≠ z) →
        feasible dx dy (rx ∘ r) (ry ∘ r) ts O.1 K →
        cost (dist dx dy db) A (ts.map r) ≤ 44800 * K := by
  obtain ⟨vB,cB⟩ := candidate (d:=Pair.dist dx dy) (hit:=Pair.hit rx ry) mx my rx ry
    ok id (fun _ _ => rfl) (fun _ _ h => h)
  let B := project rx ry H
  let keep := fun r => decide (rb r ≠ z)
  let A : Strategy R (State X Y Z) := fun rs =>
    (B (rs.filter keep), if ∀ i ∈ rs, rb i ≠ z then O.2 else z)
  have available (rs : List R) (h : Legal rx ry rb z rs) :
      named rx ry (rs.filter keep) := by
    intro r hr eq
    obtain ⟨hi,hk⟩ := List.mem_filter.mp hr
    exact (of_decide_eq_true hk) ((h.1 r hi).mp (Prod.mk.inj eq))
  have off (rs : List R) (none : ∀ i ∈ rs, rb i ≠ z) : A rs = (B rs,O.2) := by
    have eq : rs.filter keep = rs := List.filter_eq_self.mpr (fun i hi => decide_eq_true (none i hi))
    simp only [A,eq,if_pos none]
  have charge (rs : List R) (none : ∀ i ∈ rs, rb i ≠ z) :
      cost (dist dx dy db) A rs = cost (Pair.dist dx dy) B rs := by
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      have prev : ∀ i ∈ rs, rb i ≠ z := fun i hi => none i (List.mem_append_left _ hi)
      rw [cost_snoc,cost_snoc,ih prev,off _ prev,off _ none]
      simp [dist,Pair.dist,mb.zero]
  refine ⟨⟨?_,?_⟩,?_⟩
  · change A [] = O
    rw [off [] (by simp),show B [] = O.1 from vB.1]
  · intro rs r h
    change hit rx ry rb r (A (rs ++ [r]))
    by_cases hz : rb r = z
    · have neg : ¬(∀ i ∈ rs ++ [r], rb i ≠ z) := fun f => f r (by simp) hz
      exact Or.inr (by simp only [A,if_neg neg,hz])
    · have valid := available _ h
      have eq : (rs ++ [r]).filter keep = rs.filter keep ++ [r] := by
        simp [List.filter_append,keep,hz]
      rw [eq] at valid
      apply Or.inl
      simp only [A,eq]
      exact vB.2 _ _ valid
  · intro ts r K legal none possible
    have hr : ∀ a ∈ ts.map r, rb a ≠ z := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact none i hi
    have named' := available _ legal
    rw [List.filter_eq_self.mpr (fun i hi => decide_eq_true (hr i hi))] at named'
    change cost (dist dx dy db) A _ ≤ _
    rw [charge _ hr]
    exact cB _ _ _ named' possible

variable {O : State X Y Z} {F : Oracle X Z} {G : Oracle Y Z} {H : Oracle X Y}

theorem candidate_bound (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (f : Correct dx db (O.1.1,O.2) F) (g : Correct dy db (O.1.2,O.2) G)
    (h : Correct dx dy O.1 H) :
    let A := candidates rx ry rb z O F G H
    (∀ i, Valid (hit rx ry rb) (Legal rx ry rb z) O (A i)) ∧
      ∀ (n : ℕ) (r : ℕ → R) (P U : ℝ),
        let rs := (List.range n).map r
        Legal rx ry rb z rs → Phase.Opt (dist dx dy db) O (rs.map (hit rx ry rb)) P →
        Beta dx dy db (rx ∘ r) (ry ∘ r) (rb ∘ r) n U →
        ∃ i, cost (dist dx dy db) (A i) rs ≤ 44800 * (P + 2*U) := by
  let bits := fun r => some (rb r)
  obtain ⟨v₁,c₁⟩ := candidate (d:=dist dx dy db) (hit:=hit rx ry rb) mx mb rx bits
    f (fun u => ((u.1,O.1.2),u.2)) (by simp [dist,Pair.dist,my.zero]) (by
      rintro r u (j|j)
      · exact Or.inl (Or.inl j)
      · exact Or.inr (Option.some.inj j))
  obtain ⟨v₂,c₂⟩ := candidate (d:=dist dx dy db) (hit:=hit rx ry rb) my mb ry bits
    g (fun u => ((O.1.1,u.1),u.2)) (by simp [dist,Pair.dist,mx.zero]) (by
      rintro r u (j|j)
      · exact Or.inl (Or.inr j)
      · exact Or.inr (Option.some.inj j))
  obtain ⟨v₃,c₃⟩ := bothSlots mx my mb rx ry rb z O h
  refine ⟨?_,?_⟩
  · intro i
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl
    · exact ⟨v₁.1,fun _ _ _ => v₁.2 _ _ (bit_named _ _ _)⟩
    · exact ⟨v₂.1,fun _ _ _ => v₂.2 _ _ (bit_named _ _ _)⟩
    · exact v₃
  · intro n r P U rs hrs opt free
    have legal : Legal (rx ∘ r) (ry ∘ r) (rb ∘ r) z (List.range n) :=
      ⟨fun _ hi => hrs.1 _ (List.mem_map_of_mem hi),(List.chain'_map r).mp hrs.2⟩
    unfold rs at opt
    rw [List.map_map] at opt
    rcases beta_compare mx my mb legal free opt with k|k|⟨no,k⟩
    · exact ⟨0,c₁ (List.range n) r _ (bit_named _ _ _) k⟩
    · exact ⟨1,c₂ (List.range n) r _ (bit_named _ _ _) k⟩
    · exact ⟨2,c₃ (List.range n) r _ hrs no k⟩

theorem combined_bound (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (f : Correct dx db (O.1.1,O.2) F) (g : Correct dy db (O.1.2,O.2) G)
    (h : Correct dx dy O.1 H) :
    let A := combined dx dy db rx ry rb z O F G H
    Valid (hit rx ry rb) (Legal rx ry rb z) O A ∧
      ∀ (n : ℕ) (r : ℕ → R) (P U : ℝ),
        let rs := (List.range n).map r
        Legal rx ry rb z rs → Phase.Opt (dist dx dy db) O (rs.map (hit rx ry rb)) P →
        Beta dx dy db (rx ∘ r) (ry ∘ r) (rb ∘ r) n U →
        cost (dist dx dy db) A rs ≤ 24 * (44800 * (P + 2*U)) := by
  let A := candidates rx ry rb z O F G H
  let live := fun _ : Fin 3 => Legal rx ry rb z
  obtain ⟨valid,one⟩ := candidate_bound mx my mb rx ry rb z f g h
  have M := metric mx my mb
  have permanent : ∀ i u r, live i (u ++ [r]) → live i u := fun _ _ _ t => (closed.2 _ _ t).1
  refine ⟨⟨(valid _).1,fun _ _ t => (valid _).2 _ _ t⟩,?_⟩
  intro n r P U rs hrs opt free
  obtain ⟨i,cheap⟩ := one n r P U hrs opt free
  have hi : live i rs := hrs
  have inv := Combine.invariant (i:=i) (alive:=live) M (by decide) A (fun j => (valid j).1) permanent rs hi
  have sel := Combine.pick_spec (i:=i) (alive:=live) M A (by decide) rs hi
  have base := Combine.paid inv (Combine.level_nn (i:=i) (alive:=live) M A rs hi) ((Combine.mem_pool _ _ _ _ _).mp sel).2
    (Finset.card_pos.mpr ⟨_,sel⟩)
  have paid := (le_add_of_nonneg_right (cost_nonneg M _ _)).trans base
  have scale : Combine.level (dist dx dy db) A live rs ≤ 2 * (44800 * (P + 2*U)) :=
    (Combine.dyadic_bounds (Combine.lower (i:=i) (alive:=live) M A _ hi)).2.trans
      (mul_le_mul_of_nonneg_left ((Combine.best_spec (i:=i) _ A live rs hi).2.trans cheap) (by norm_num))
  exact paid.trans (by norm_num; linarith only [scale])

theorem copy_bound (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (mb : Phase.DistLaws db) (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z)
    (f : Correct dx db (O.1.1,O.2) F) (g : Correct dy db (O.1.2,O.2) G)
    (h : Correct dx dy O.1 H) :
    let A := combined dx dy db rx ry rb z O F G H
    Valid (hit rx ry rb) (Legal rx ry rb z) O A ∧
      ∀ rs, Legal rx ry rb z rs → ∀ P w,
        Phase.Opt (dist dx dy db) O (rs.map (hit rx ry rb)) P →
        Phase.FreeWork (dist dx dy db) (rs.map (hit rx ry rb)) w →
        ∀ v, Phase.Independent (dist dx dy db) w v 3 →
          cost (dist dx dy db) A rs ≤ 48 * 44800 * (P + Phase.sum (fun i => w (v i)) 3) := by
  obtain ⟨valid,charge⟩ := combined_bound mx my mb rx ry rb z f g h
  refine ⟨valid,?_⟩
  intro rs hrs P w opt free v sep
  obtain ⟨_,pay⟩ := opt.1
  have nn : 0 ≤ P := ((metric mx my mb).nn _ _).trans (pay.direct (metric mx my mb))
  have sum_nn : 0 ≤ Phase.sum (fun i => w (v i)) 3 := by
    apply Phase.sumNN
    intro i _
    obtain ⟨_,h⟩ := (free (v i)).1
    exact ((metric mx my mb).nn _ _).trans (h.direct (metric mx my mb))
  cases rs with
  | nil =>
    rw [cost_nil]
    exact mul_nonneg (by norm_num) (add_nonneg nn sum_nn)
  | cons r₀ rest =>
    let rs := r₀ :: rest
    let get := fun i : ℕ => if h : i < rs.length then rs[i] else r₀
    let ts := List.range rs.length
    have word : ts.map get = r₀ :: rest := by
      apply List.ext_getElem (by simp [ts,rs])
      intro i hi hi'
      have inRange : i < rs.length := hi'
      simp only [ts,List.getElem_map,List.getElem_range,get,dif_pos inRange]
      rfl
    rw [←word] at hrs opt free
    have legal : Legal (rx ∘ get) (ry ∘ get) (rb ∘ get) z ts :=
      ⟨fun _ hi => hrs.1 _ (List.mem_map_of_mem hi),(List.chain'_map get).mp hrs.2⟩
    obtain ⟨U,hu⟩ := beta_exists mx my mb O (rx ∘ get) (ry ∘ get) (rb ∘ get) rs.length
    rw [List.map_map] at free
    have spliceBound := beta_splice mx my mb legal hu free sep
    rw [←word]
    exact (charge _ get P U hrs opt hu).trans (by linarith only [nn,spliceBound])

theorem startup (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db) :
    Startup (dist dx dy db) (hit rx ry rb) (Legal rx ry rb z) (48 * 44800) 3 := by
  intro O
  obtain ⟨F,f⟩ := oracle mx mb (O.1.1,O.2)
  obtain ⟨G,g⟩ := oracle my mb (O.1.2,O.2)
  obtain ⟨H,h⟩ := oracle mx my O.1
  exact ⟨_,copy_bound (O:=O) mx my mb rx ry rb z f g h⟩

/-- Strict bypass algorithm on every consecutive segment. The metric can
be fixed before the input is known, with each leaf named by its intrinsic
radius as well as its gap number. No future request is an argument to the
strategy. -/
theorem competitive (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) :
    Competitive (dist dx dy db) (hit rx ry rb) (Legal rx ry rb z) 17203212800 := by
  have e : RSS (48 * 44800) 3 = 17203212800 := by norm_num [RSS]
  rw [← e]
  exact transform (metric mx my mb) closed (regular mx my mb) (by decide)
    (by norm_num) (startup mx my mb)
end Online.By
