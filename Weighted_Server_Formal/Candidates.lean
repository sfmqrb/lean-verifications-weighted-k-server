import SideDefs
import OuterBridge
import BasicServer
import TwoCompetitive

/-!
Section 6. Construct the three pair strategies and the split strategy Q on
the actual request stream. Failure is encoded as a prefix-closed live set.
The pair bound holds against every feasible pair path, including its final move.
-/
noncomputable section
namespace PairBridge.Candidates
open ServerCover Online
open scoped Classical

section Project
variable {S T R : Type} {d : S → S → ℝ} {e : T → T → ℝ}
  {hit : R → S → Prop} {target : R → T → Prop}
  {x z : S} {vs : List (S → Prop)} {t : ℝ}

/-- Filter a path by retaining a request precisely when the projected system
can serve it using the projected state. The hypothesis only concerns states
within the original path's budget. -/
theorem project (m : Phase.DistLaws d) (f : S → T) (keep : R → Bool)
    (lip : ∀ a b, e (f a) (f b) ≤ d a b)
    (h : Phase.Path d x vs z t) (rs : List R) (eq : vs = rs.map hit)
    (valid : ∀ r y, d x y ≤ t → hit r y → keep r → target r (f y)) :
    ∃ u, Phase.Path e (f x) ((rs.filter keep).map target) (f z) u ∧ u ≤ t := by
  induction h generalizing rs with
  | idle x =>
    cases rs with
    | nil => exact ⟨0,.idle _,le_rfl⟩
    | cons => simp at eq
  | @move x y z vs t _ ih =>
    obtain ⟨u,path,le⟩ := ih rs eq (fun r a ha =>
      valid r a ((m.tri _ y _).trans (add_le_add_left ha _)))
    exact ⟨_,.move path,add_le_add (lip x y) le⟩
  | @hit x z vs r t served tail ih =>
    cases rs with
    | nil => simp at eq
    | cons a rs =>
      obtain ⟨rfl,e'⟩ := List.cons.inj eq
      obtain ⟨u,path,le⟩ := ih rs e' valid
      rw [List.filter_cons]
      split
      next ha =>
        have bound : d x x ≤ t := by rw [m.zero]; exact (m.nn _ _).trans (tail.direct m)
        exact ⟨_,.hit (valid a x bound served ha) path,le⟩
      next => exact ⟨_,path,le⟩

theorem filteredCost (m : Phase.DistLaws d) (A : Strategy R S) (keep : R → Bool) (rs : List R) :
    cost d (fun u => A (u.filter keep)) rs = cost d A (rs.filter keep) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton u r ih =>
    rw [cost_snoc,ih]
    cases h : keep r
    · simp [List.filter_append,h,m.zero]
    · simp [List.filter_append,h,cost_snoc]

theorem mapCost (A : Strategy R S) (f : S → T)
    (iso : ∀ a b, e (f a) (f b) = d a b) (rs : List R) :
    cost e (fun u => f (A u)) rs = cost d A rs := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton u r ih => rw [cost_snoc,cost_snoc,ih,iso]

end Project

variable {X : Type}

def live (eligible : X → Label → Prop) (a b : Label) (rs : List X) : Prop :=
  ∀ r ∈ rs, eligible r a ∨ eligible r b

theorem live_perm (eligible : X → Label → Prop) (a b : Label) (rs : List X) (r : X)
    (h : live eligible a b (rs ++ [r])) : live eligible a b rs :=
  fun _ ht => h _ (List.mem_append_left _ ht)

theorem live_closed (eligible : X → Label → Prop) (a b : Label) : Closed (live eligible a b) :=
  ⟨by simp [live], fun _ _ h =>
    ⟨fun _ hr => h _ (List.mem_append_left _ hr),fun _ hr => h _ (List.mem_append_right _ hr)⟩⟩

def near (D : Transfer.Dist X ℝ) (O : State X) (B : ℝ) (r : X) : Bool :=
  decide (D.d (O .L) r ≤ B)

def splitLive (D : Transfer.Dist X ℝ) (eligible : X → Label → Prop) (O : State X) (B : ℝ)
    (rs : List X) : Prop :=
  live eligible .H2 .H3 (rs.filter (fun r => !(near D O B r)))

theorem splitLive_perm (D : Transfer.Dist X ℝ) (eligible : X → Label → Prop)
    (O : State X) (B : ℝ) (rs : List X) (r : X)
    (h : splitLive D eligible O B (rs ++ [r])) : splitLive D eligible O B rs := by
  unfold splitLive at *
  rw [List.filter_append] at h
  exact ((live_closed _ _ _).2 _ _ h).1

def name (eligible : X → Label → Prop) (i : Label) (x : X) : Option X :=
  if eligible x i then some x else none

theorem name_iff (eligible : X → Label → Prop) (i : Label) (x y : X) :
    name eligible i x = some y ↔ y = x ∧ eligible x i := by
  by_cases h : eligible x i <;> simp [name,h,eq_comm]

theorem named (eligible : X → Label → Prop) (a b : Label) :
    ∀ rs, live eligible a b rs → ∀ r ∈ rs,
      (name eligible a r,name eligible b r) ≠ (none,none) := by
  intro rs h r hr
  rcases h r hr with ha|hb
  · simp [name,ha]
  · simp [name,hb]

def slots (p : PairBridge.Pair X) : X × X := (p false, p true)

theorem hit_iff (eligible : X → Label → Prop) (a b : Label) (r : X) (q : PairBridge.Pair X) :
    Online.Pair.hit (name eligible a) (name eligible b) r (slots q) ↔ hit2S eligible a b r q := by
  simp only [Online.Pair.hit, name_iff, slots, hit2S]

variable (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop) (O : State X)

theorem dLaws : Phase.DistLaws D.d :=
  ⟨RealSplice.distance_nonnegative D,D.zero,D.sym,D.tri⟩

def coord (i : Label) (x y : X) : ℝ := price 1 v u i * D.d x y

theorem coord_laws (hv : 1 ≤ v) (hu : v ≤ u) (i : Label) :
    Phase.DistLaws (coord D v u i) :=
  scaled_laws (dLaws D) (zero_le_one.trans (price_min 1 v u hv hu i))

theorem pair_live (hv : 1 ≤ v) (hu : v ≤ u) (a b : Label) {x y : PairBridge.Pair X}
    {rs : List X} {P : ℝ}
    (h : Phase.Path (pairDist D 1 v u a b) x (rs.map (hit2S eligible a b)) y P) :
    live eligible a b rs := by
  obtain ⟨p,served,_⟩ := path_states (pair_laws D 1 v u zero_le_one hv hu a b) h
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  exact (served i hi).imp And.right And.right

theorem slotsCandidate (hv : 1 ≤ v) (hu : v ≤ u) (a b : Label) :
    ∃ A : Strategy X (X × X),
      Valid (Online.Pair.hit (name eligible a) (name eligible b))
        (live eligible a b) (O a,O b) A ∧
      ∀ rs y P, Phase.Path (pairDist D 1 v u a b) (tuple (O a) (O b))
        (rs.map (hit2S eligible a b)) y P →
        cost (Online.Pair.dist (coord D v u a) (coord D v u b)) A rs ≤ 44800 * P := by
  have mx := coord_laws D v u hv hu a
  have my := coord_laws D v u hv hu b
  have reg := Online.Pair.regular mx my (named eligible a b)
  obtain ⟨A,valid,price⟩ :=
    two_competitive mx my (live_closed eligible a b) (named eligible a b) (O a,O b)
  refine ⟨A, valid, ?_⟩
  intro rs y P path
  have alive := pair_live D v u eligible hv hu a b path
  obtain ⟨q,hq⟩ := (reg (O a,O b) rs alive).1
  have lip (x y : PairBridge.Pair X) :
      Online.Pair.dist (coord D v u a) (coord D v u b) (slots x) (slots y) ≤
      pairDist D 1 v u a b x y := le_rfl
  obtain ⟨c,pc,low⟩ := project (target:=Online.Pair.hit (name eligible a) (name eligible b))
    (hit:=hit2S eligible a b) (pair_laws D 1 v u zero_le_one hv hu a b)
    slots (fun _ => true) lip path rs rfl
    (fun r x _ hx _ => (hit_iff eligible a b r x).mpr hx)
  rw [List.filter_true] at pc
  have bound : q ≤ P := (hq.2 _ _ pc).trans low
  exact (price rs alive q hq).trans (mul_le_mul_of_nonneg_left bound (by norm_num))

def place (O : State X) (a b : Label) (x : X × X) (i : Label) : X :=
  if i = a then x.1 else if i = b then x.2 else O i

theorem place_iso (a b : Label) (ab : a ≠ b) (x y : X × X) :
    three D 1 v u (place O a b x) (place O a b y) =
    Online.Pair.dist (coord D v u a) (coord D v u b) x y := by
  cases a <;> cases b <;> simp [place,three,Online.Pair.dist,coord,price,D.zero,add_comm] at ab ⊢

theorem pairCandidate (hv : 1 ≤ v) (hu : v ≤ u) (a b : Label) (ab : a ≠ b) :
    ∃ A, Valid (hit3S eligible) (live eligible a b) O A ∧
      ∀ rs y P, Phase.Path (pairDist D 1 v u a b) (tuple (O a) (O b))
        (rs.map (hit2S eligible a b)) y P →
        cost (three D 1 v u) A rs ≤ 44800 * P := by
  obtain ⟨A,hA,ca⟩ := slotsCandidate D v u eligible O hv hu a b
  refine ⟨fun rs => place O a b (A rs), ⟨?_,?_⟩, ?_⟩
  · dsimp only; rw [hA.1]; funext i; unfold place; split
    · next h => rw [h]
    · split
      · next h => rw [h]
      · rfl
  · intro rs r hr
    rcases (hA.2 rs r hr) with h|h
    · obtain ⟨x,y⟩ := (name_iff _ _ _ _).mp h
      exact ⟨a,by simp [place,x],y⟩
    · obtain ⟨x,y⟩ := (name_iff _ _ _ _).mp h
      exact ⟨b,by simp [place,x,ab.symm],y⟩
  · intro rs y P path
    rw [mapCost A (place O a b) (place_iso D v u O a b ab)]
    exact ca rs y P path


theorem walk_last (x : X) (rs : List X) (r : X) :
    walk D.d x (rs ++ [r]) = walk D.d x rs + D.d (rs.getLastD x) r := by
  induction rs generalizing x with
  | nil => simp [walk]
  | cons a rs ih => rw [List.cons_append,walk,walk,ih,List.getLastD_cons,add_assoc]

theorem light_cost (x : X) (rs : List X) :
    cost D.d (fun u => u.getLastD x) rs = walk D.d x rs := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton u r ih =>
    rw [cost_snoc, ih, walk_last]
    simp

theorem shortLight (B : ℝ) (nonneg : 0 ≤ B) (rs : List X) :
    cost D.d (fun u => u.getLastD (O .L)) (rs.filter (near D O B)) ≤
      B + length D.d (rs.filter (near D O B)) := by
  rw [light_cost]
  cases h : rs.filter (near D O B) with
  | nil => simpa [walk, length] using nonneg
  | cons x xs =>
    have hx : x ∈ rs.filter (near D O B) := by rw [h]; simp
    have e : D.d (O .L) x ≤ B := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [walk,length_walk]
    exact add_le_add_right e _

def glue (x : X) (s : X × X) : State X
  | .L => x
  | .H2 => s.1
  | .H3 => s.2

theorem glue_cost (L : Strategy X X) (H : Strategy X (X × X)) (rs : List X) :
    cost (three D 1 v u) (fun t => glue (L t) (H t)) rs =
    cost D.d L rs + cost (Online.Pair.dist (coord D v u .H2) (coord D v u .H3)) H rs := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [cost_snoc, ih, cost_snoc, cost_snoc]
    simp only [three,glue,Online.Pair.dist,coord,price]
    ring

theorem heavy_projection (B : ℝ) (hv : 1 ≤ v) (hu : v ≤ u)
    {rs : List X} {y : State X} {P : ℝ}
    (h : Phase.Path (three D 1 v u) O (rs.map (hit3S eligible)) y P) (low : P ≤ B) :
    ∃ z c, Phase.Path (pairDist D 1 v u .H2 .H3) (tuple (O .H2) (O .H3))
      ((rs.filter (fun r => !(near D O B r))).map (hit2S eligible .H2 .H3)) z c ∧ c ≤ P := by
  have hv0 := zero_le_one.trans hv
  have hu0 := hv0.trans hu
  let f := fun x : State X => tuple (x .H2) (x .H3)
  have lip : ∀ a b, pairDist D 1 v u .H2 .H3 (f a) (f b) ≤ three D 1 v u a b := by
    intro a b
    simp only [pairDist,two,f,price,tuple,three,one_mul]
    linarith only [RealSplice.distance_nonnegative D (a .L) (b .L)]
  refine ⟨f y, project (hit := hit3S eligible) (three_laws D 1 v u zero_le_one hv0 hu0)
    f _ lip h rs rfl ?_⟩
  rintro r a ha ⟨j,hj,hserve⟩ keep
  cases j with
  | H2 => exact Or.inl ⟨hj,hserve⟩
  | H3 => exact Or.inr ⟨hj,hserve⟩
  | L =>
    have light : D.d (O .L) r ≤ B := by
      unfold three at ha
      rw [←hj]
      linarith only [ha,low,mul_nonneg hv0 (RealSplice.distance_nonnegative D (O .H2) (a .H2)),
        mul_nonneg hu0 (RealSplice.distance_nonnegative D (O .H3) (a .H3))]
    simp [near,light] at keep

theorem splitCandidate (B : ℝ) (hv : 1 ≤ v) (hu : v ≤ u) (light : ∀ r, eligible r .L) :
    ∃ A, Valid (hit3S eligible) (splitLive D eligible O B) O A ∧
      ∀ rs P, Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P → P ≤ B →
        splitLive D eligible O B rs ∧
        cost (three D 1 v u) A rs ≤ 44800 * B + B + length D.d (rs.filter (near D O B)) := by
  obtain ⟨A,hA,cA⟩ := slotsCandidate D v u eligible O hv hu .H2 .H3
  let inside := near D O B
  let outside := fun r => !(inside r)
  let L : Strategy X X := fun rs => (rs.filter inside).getLastD (O .L)
  let H : Strategy X (X × X) := fun rs => A (rs.filter outside)
  refine ⟨fun rs => glue (L rs) (H rs),⟨?_,?_⟩,?_⟩
  · change glue (O .L) (A []) = O
    rw [hA.1]
    funext i; cases i <;> rfl
  · intro rs r hr
    by_cases h : inside r
    · refine ⟨.L,?_,light r⟩
      change ((rs ++ [r]).filter inside).getLastD (O .L) = r
      simp [List.filter_append,h]
    · have hout : outside r := by simp [outside,h]
      have eq : (rs ++ [r]).filter outside = rs.filter outside ++ [r] := by
        simp [List.filter_append,hout]
      change live eligible .H2 .H3 ((rs ++ [r]).filter outside) at hr
      rw [eq] at hr
      rcases hA.2 _ _ hr with h1|h2
      · obtain ⟨e,legal⟩ := (name_iff _ _ _ _).mp h1
        exact ⟨.H2,by simp only [glue,H,eq]; exact e, legal⟩
      · obtain ⟨e,legal⟩ := (name_iff _ _ _ _).mp h2
        exact ⟨.H3,by simp only [glue,H,eq]; exact e, legal⟩
  · intro rs P opt low
    obtain ⟨z,path⟩ := opt.1
    obtain ⟨y,c,hc,cp⟩ := heavy_projection D v u eligible O B hv hu path low
    refine ⟨pair_live D v u eligible hv hu .H2 .H3 hc,?_⟩
    have model := three_laws D 1 v u zero_le_one (zero_le_one.trans hv) ((zero_le_one.trans hv).trans hu)
    have nonneg := ((model.nn _ _).trans (path.direct model)).trans low
    rw [glue_cost]
    have lightPay : cost D.d L rs ≤ B + length D.d (rs.filter inside) := by
      unfold L
      rw [filteredCost (dLaws D) (fun u => u.getLastD (O .L)) inside rs]
      exact shortLight D O B nonneg rs
    have heavyPay : cost (Online.Pair.dist (coord D v u .H2) (coord D v u .H3)) H rs ≤ 44800 * B := by
      unfold H
      rw [filteredCost (Online.Pair.metric (coord_laws D v u hv hu .H2)
        (coord_laws D v u hv hu .H3)) A outside rs]
      exact (cA _ y c hc).trans (mul_le_mul_of_nonneg_left (cp.trans low) (by norm_num))
    exact (add_le_add lightPay heavyPay).trans (by unfold inside; apply le_of_eq; ring)

end PairBridge.Candidates
