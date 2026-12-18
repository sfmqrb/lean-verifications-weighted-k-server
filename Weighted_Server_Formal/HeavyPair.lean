import Candidates
import AnchorDefs

/-! The fixed pair of heavy servers in the disjoint-side problem.
If both benchmark paths visit their own balls we can reach their starts.
If one avoids its ball, disjointness excludes every eligible request in
that ball. The optimum then projects to the remaining pair. -/
noncomputable section
namespace PairBridge.HeavyPair
open ServerCover

variable {X : Type}

private theorem exchange_aux {D : Transfer.Dist X ℝ} {v u : ℝ}
    {eligible : X → Label → Prop} {a b : Label} {x y : Pair X} {β : ℝ}
    {vs : List (Pair X → Prop)}
    (path : Phase.Path (pairDist D 1 v u a b) x vs y β)
    (rs : List X) (eq : vs = rs.map (hit2S eligible a b)) :
    Phase.Path (pairDist D 1 v u b a) (tuple (x true) (x false))
      (rs.map (hit2S eligible b a)) (tuple (y true) (y false)) β := by
  induction path generalizing rs with
  | idle z =>
    have hz : rs = [] := by simpa using eq.symm
    subst rs; exact .idle _
  | @move x y z _ t _ ih =>
    have ht := Phase.Path.move (x:=tuple (x true) (x false)) (ih rs eq)
    have hd : pairDist D 1 v u b a (tuple (x true) (x false)) (tuple (y true) (y false)) =
        pairDist D 1 v u a b x y := by
      simp [pairDist,two,tuple,add_comm]
    rw [hd] at ht
    exact ht
  | @hit x z _ r t hr _ ih =>
    cases rs with
    | nil => contradiction
    | cons s rs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      exact .hit (show hit2S eligible b a s (tuple (x true) (x false)) from Or.symm hr) (ih rs tail)

theorem exchange {D : Transfer.Dist X ℝ} {v u : ℝ}
    {eligible : X → Label → Prop} {a b : Label} {x y : Pair X} {rs : List X} {β : ℝ}
    (path : Phase.Path (pairDist D 1 v u a b) x (rs.map (hit2S eligible a b)) y β) :
    Phase.Path (pairDist D 1 v u b a) (tuple (x true) (x false))
      (rs.map (hit2S eligible b a)) (tuple (y true) (y false)) β :=
  exchange_aux path rs rfl

def affordable (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop)
    (O : State X) (rs : List X) (a b : Label) (A : ℝ) :=
  ∃ z t, Phase.Path (pairDist D 1 v u a b) (tuple (O a) (O b))
    (rs.map (hit2S eligible a b)) z t ∧ t ≤ A

/-- Record every benchmark move, including the initial state and any
terminal move. Hits leave the state unchanged. -/
private theorem benchmark_trace {S : Type} {d : S → S → ℝ} {x y : S}
    {vs : List (S → Prop)} {β : ℝ} (path : Phase.Path d x vs y β) :
    ∃ xs, Online.walk d x xs = β ∧ ∀ r ∈ vs, ∃ z ∈ x::xs, r z := by
  induction path with
  | idle => exact ⟨[],rfl,by simp⟩
  | @move x y z _ t _ ih =>
    obtain ⟨xs,pay,hits⟩ := ih
    refine ⟨y::xs,by rw [Online.walk,pay],?_⟩
    intro r hr
    obtain ⟨a,ha,hit⟩ := hits r hr
    exact ⟨a,List.mem_cons_of_mem _ ha,hit⟩
  | @hit x y _ q _ serve _ ih =>
    obtain ⟨xs,pay,hits⟩ := ih
    refine ⟨xs,pay,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨x,List.mem_cons_self,serve⟩
    exact hits r h

private theorem walk_hit {d : X → X → ℝ} (m : Phase.DistLaws d) (x y : X)
    (xs : List X) (hit : y ∈ x::xs) : d x y ≤ Online.walk d x xs := by
  induction xs generalizing x with
  | nil => simp at hit; rw [hit,m.zero]; exact le_rfl
  | cons z zs ih =>
    rcases List.mem_cons.mp hit with rfl|h
    · rw [m.zero]; exact Online.walk_nonneg m _ _
    · rw [Online.walk]
      exact (m.tri x z y).trans (add_le_add_left (ih z h) _)

variable (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop)
    (O : State X) (rs : List X)

private theorem walk_cost (x : Pair X) (xs : List (Pair X)) :
    Online.walk (pairDist D 1 v u .H2 .H3) x xs =
      Online.walk (Candidates.coord D v u .H2) (x false) (xs.map (fun p => p false)) +
      Online.walk (Candidates.coord D v u .H3) (x true) (xs.map (fun p => p true)) := by
  induction xs generalizing x with
  | nil => simp [Online.walk]
  | cons y ys ih =>
    rw [Online.walk,ih]
    simp only [List.map_cons,Online.walk,pairDist,two,Candidates.coord]
    ring

private def forced (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop)
    (O : State X) (rs : List X) (B : ℝ) (a : Label) :=
  ∃ t ∈ rs, eligible t a ∧ Candidates.coord D v u a (O a) t ≤ B

private theorem both_visits (hv : 1 ≤ v) (hu : v ≤ u)
    {B β : ℝ} {x y : Pair X}
    (path : Phase.Path (pairDist D 1 v u .H2 .H3) x (rs.map (hit2S eligible .H2 .H3)) y β)
    {xs : List (Pair X)} (pay : Online.walk (pairDist D 1 v u .H2 .H3) x xs = β)
    (a : ∃ t ∈ x::xs, Candidates.coord D v u .H2 (O .H2) (t false) ≤ B)
    (b : ∃ s ∈ x::xs, Candidates.coord D v u .H3 (O .H3) (s true) ≤ B) :
    affordable D v u eligible O rs .H2 .H3 (2*B+2*β) := by
  obtain ⟨t,ht,dt⟩ := a
  obtain ⟨s,hs,ds⟩ := b
  have hit₂ : t false ∈ (x::xs).map (fun q => q false) := List.mem_map.mpr ⟨t,ht,rfl⟩
  have hit₃ : s true ∈ (x::xs).map (fun q => q true) := List.mem_map.mpr ⟨s,hs,rfl⟩
  have m₂ := Candidates.coord_laws D v u hv hu .H2
  have m₃ := Candidates.coord_laws D v u hv hu .H3
  have l₂ := walk_hit m₂ (x false) _ _ hit₂
  have l₃ := walk_hit m₃ (x true) _ _ hit₃
  rw [m₂.sym] at l₂
  rw [m₃.sym] at l₃
  rw [walk_cost] at pay
  refine ⟨y,_,.move path,?_⟩
  change Candidates.coord D v u .H2 (O .H2) (x false) +
    Candidates.coord D v u .H3 (O .H3) (x true) + β ≤ _
  linarith only [dt,ds,l₂,l₃,pay,m₂.tri (O .H2) (t false) (x false),m₃.tri (O .H3) (s true) (x true)]

private theorem omit_forced (hv : 1 ≤ v) (hu : v ≤ u)
    {P B : ℝ} (opt : Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P)
    (cap : P ≤ B) (a b : Label) (sides : (a = .H2 ∧ b = .H3) ∨ (a = .H3 ∧ b = .H2))
    (absent : ¬forced D v u eligible O rs B b) :
    affordable D v u eligible O rs .L a B := by
  classical
  let f := fun x : State X => tuple (x .L) (x a)
  have v₀ := zero_le_one.trans hv
  have u₀ := v₀.trans hu
  have m := three_laws D 1 v u zero_le_one v₀ u₀
  have lip (x y : State X) : pairDist D 1 v u .L a (f x) (f y) ≤ three D 1 v u x y := by
    have hv' := mul_nonneg v₀ (RealSplice.distance_nonnegative D (x .H2) (y .H2))
    have hu' := mul_nonneg u₀ (RealSplice.distance_nonnegative D (x .H3) (y .H3))
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [f,pairDist,two,price,tuple,three] <;> linarith only [hv',hu']
  have valid (r : X) (y : State X) (inBudget : three D 1 v u O y ≤ P)
      (served : hit3S eligible r y) (hr : decide (r ∈ rs) = true) :
      hit2S eligible .L a r (f y) := by
    obtain ⟨j,rfl,hj⟩ := served
    by_cases isL : j = .L
    · subst j; exact .inl ⟨rfl,hj⟩
    by_cases isA : j = a
    · subst j; exact .inr ⟨rfl,hj⟩
    have isB : j = b := by
      rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases j <;> simp_all
    subst j
    apply False.elim
    refine absent ⟨_,of_decide_eq_true hr,hj,?_⟩
    have hL := RealSplice.distance_nonnegative D (O .L) (y .L)
    have hv' := mul_nonneg v₀ (RealSplice.distance_nonnegative D (O .H2) (y .H2))
    have hu' := mul_nonneg u₀ (RealSplice.distance_nonnegative D (O .H3) (y .H3))
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [Candidates.coord,price,three] at inBudget ⊢ <;>
      linarith only [inBudget,cap,hL,hv',hu']
  obtain ⟨z,path⟩ := opt.1
  obtain ⟨t,pt,le⟩ := Candidates.project (target:=hit2S eligible .L a)
    (hit:=hit3S eligible) m f (fun r => decide (r ∈ rs)) lip path rs rfl valid
  rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true h)] at pt
  exact ⟨_,_,pt,le.trans cap⟩

theorem cases_heavy (hv : 1 ≤ v) (hu : v ≤ u)
    (disjoint : ∀ x, eligible x .H2 → eligible x .H3 → False)
    {P B β : ℝ} (opt : Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P)
    (cap : P ≤ B) {x y : Pair X}
    (path : Phase.Path (pairDist D 1 v u .H2 .H3) x (rs.map (hit2S eligible .H2 .H3)) y β) :
    affordable D v u eligible O rs .H2 .H3 (2*B+2*β) ∨
    affordable D v u eligible O rs .L .H2 B ∨ affordable D v u eligible O rs .L .H3 B := by
  obtain ⟨xs,pay,hits⟩ := benchmark_trace path
  by_cases h₂ : ∃ t ∈ x::xs, Candidates.coord D v u .H2 (O .H2) (t false) ≤ B
  · by_cases h₃ : ∃ s ∈ x::xs, Candidates.coord D v u .H3 (O .H3) (s true) ≤ B
    · exact .inl (both_visits D v u eligible O rs hv hu path pay h₂ h₃)
    · refine .inr (.inl (omit_forced D v u eligible O rs hv hu opt cap .H2 .H3
        (.inl ⟨rfl,rfl⟩) ?_))
      rintro ⟨r,hr,allowed,near⟩
      obtain ⟨s,hs,hit⟩ := hits _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      have eq := (hit.resolve_left (fun e => disjoint _ e.2 allowed)).1
      exact h₃ ⟨s,hs,by rw [eq]; exact near⟩
  · refine .inr (.inr (omit_forced D v u eligible O rs hv hu opt cap .H3 .H2
      (.inr ⟨rfl,rfl⟩) ?_))
    rintro ⟨r,hr,allowed,near⟩
    obtain ⟨t,ht,hit⟩ := hits _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have eq := (hit.resolve_right (fun e => disjoint _ allowed e.2)).1
    exact h₂ ⟨t,ht,by rw [eq]; exact near⟩

end PairBridge.HeavyPair
