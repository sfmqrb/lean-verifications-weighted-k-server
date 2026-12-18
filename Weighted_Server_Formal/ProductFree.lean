import BasicServer
import Mathlib.Data.Fintype.Pi

/-!
The free-start optimum is attained on arbitrary products of metric spaces
with finite coordinate requests. Change the initial point of each coordinate
to one of the finitely many names (or a fixed default). Retrace the path
starting there and keep that coordinate fixed until its first use.
-/
noncomputable section
namespace Online

theorem free_superadd {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop}
    {rs ts : List R} {p q r : ℝ} (a : freeCost d hit rs p) (b : freeCost d hit ts q)
    (c : freeCost d hit (rs++ts) r) : p+q ≤ r := by
  obtain ⟨x,y,path⟩ := c.1
  rw [List.map_append] at path
  obtain ⟨z,v,u,pr,pt,eq⟩ := path.split_aux _ _ rfl
  exact (add_le_add (a.2 _ _ _ pr) (b.2 _ _ _ pt)).trans_eq eq

variable {I : Type} [Fintype I] {X : I → Type} {d : (i : I) → X i → X i → ℝ}

section Fix
variable [DecidableEq I]

private theorem update_price (m : ∀ i, Phase.DistLaws (d i)) (x y : (i : I) → X i) (i : I)
    (a : X i) :
    productDist d x (Function.update x i a) +
    productDist d (Function.update x i a) (Function.update y i a) ≤
    productDist d x y + productDist d y (Function.update y i a) := by
  unfold productDist
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : j = i
  · subst j
    simp only [Function.update_self,(m i).zero,add_zero]
    exact (m i).tri _ _ _
  · simp only [Function.update_of_ne e,(m j).zero,zero_add,add_zero]
    exact le_rfl

private theorem update_less (m : ∀ i, Phase.DistLaws (d i)) (x y : (i : I) → X i) (i : I)
    (a : X i) :
    productDist d (Function.update x i a) (Function.update y i a) ≤ productDist d x y := by
  apply Finset.sum_le_sum
  intro j _
  by_cases e : j = i
  · subst j
    rw [Function.update_self, Function.update_self, (m i).zero]
    exact (m i).nn _ _
  · simp only [Function.update_of_ne e]
    exact le_rfl

private theorem fix_one (m : ∀ i, Phase.DistLaws (d i))
    {x z : (i : I) → X i} {t : ℝ} {qs : List (((i : I) → X i) → Prop)}
    (h : Phase.Path (productDist d) x qs z t)
    (i : I) (good : X i → Prop)
    (legal : ∀ q ∈ qs, ∀ y, q y → ¬ good (y i) → ∀ a, q (Function.update y i a)) :
    (∃ a y v, good a ∧ Phase.Path (productDist d) (Function.update x i a) qs y v ∧
      productDist d x (Function.update x i a) + v ≤ t) ∨
    (∀ a, ∃ y v, Phase.Path (productDist d) (Function.update x i a) qs y v ∧ v ≤ t) := by
  induction h with
  | idle x => exact .inr (fun _ => ⟨_,0,.idle _,le_rfl⟩)
  | @move x y z qs t _ ih =>
    rcases ih legal with ⟨a,e,v,ha,hp,c⟩|all
    · left
      refine ⟨a,e,_,ha,.move hp,?_⟩
      linarith only [update_price m x y i a,c]
    · right
      intro a
      obtain ⟨e,v,hp,c⟩ := all a
      exact ⟨e,_,.move hp, add_le_add (update_less m _ _ _ _) c⟩
  | @hit x z qs q t hv hp ih =>
    by_cases ok : good (x i)
    · left
      refine ⟨x i,z,t,ok,?_,?_⟩
      · rw [Function.update_eq_self]
        exact .hit hv hp
      · rw [Function.update_eq_self,(productMetric m).zero,zero_add]
    have take := legal q (List.mem_cons_self) x hv ok
    rcases ih (fun r hr => legal r (List.mem_cons_of_mem _ hr)) with ⟨a,e,v,ha,p,c⟩|all
    · exact .inl ⟨a,e,v,ha,.hit (take a) p,c⟩
    · right
      intro a
      obtain ⟨e,v,p,c⟩ := all a
      exact ⟨e,v,.hit (take a) p,c⟩

private theorem fix_list (m : ∀ i, Phase.DistLaws (d i))
    {x z : (i : I) → X i} {t : ℝ} {qs : List (((i : I) → X i) → Prop)}
    (h : Phase.Path (productDist d) x qs z t)
    (good : ∀ i, X i → Prop) (default : ∀ i, ∃ a, good i a)
    (legal : ∀ i, ∀ q ∈ qs, ∀ y, q y → ¬ good i (y i) → ∀ a, q (Function.update y i a))
    (l : List I) :
    ∃ p y v, (∀ i ∈ l, good i (p i)) ∧ Phase.Path (productDist d) p qs y v ∧ v ≤ t := by
  induction l with
  | nil => exact ⟨x,z,t,by simp,h,le_rfl⟩
  | cons i l ih =>
    obtain ⟨p,y,v,hp,path,pay⟩ := ih
    have result : ∃ a e u, good i a ∧ Phase.Path (productDist d) (Function.update p i a) qs e u ∧ u ≤ v := by
      rcases fix_one m path i (good i) (legal i) with ⟨a,e,u,ha,hq,c⟩|all
      · exact ⟨a,e,u,ha,hq, (le_add_of_nonneg_left ((productMetric m).nn _ _)).trans c⟩
      · obtain ⟨a,ha⟩ := default i
        obtain ⟨e,u,hq,c⟩ := all a
        exact ⟨a,e,u,ha,hq,c⟩
    obtain ⟨a,e,u,ha,hq,c⟩ := result
    refine ⟨_,e,u,?_,hq,c.trans pay⟩
    intro j hj
    by_cases eq : j = i
    · subst j; rw [Function.update_self]; exact ha
    · rw [Function.update_of_ne eq]
      exact hp j ((List.mem_cons.mp hj).resolve_left eq)

end Fix

theorem product_free [Nonempty ((i : I) → X i)] {R : Type}
    (m : ∀ i, Phase.DistLaws (d i)) {rs : List R} {U : R → (i : I) → List (X i)}
    (named : ∀ r ∈ rs, ∃ i y, y ∈ U r i) :
    ∃ p, freeCost (productDist d) (fun r => productHit (U r)) rs p := by
  classical
  let O := Classical.arbitrary ((i : I) → X i)
  let L := fun i => (O i :: rs.flatMap fun r => U r i).toFinset
  let A := (i : I) → {y // y ∈ L i}
  let q := rs.map (fun r => productHit (U r))
  have deflt (i : I) : O i ∈ L i := by simp [L]
  let o : A := fun i => ⟨O i,deflt i⟩
  let st : A → (i : I) → X i := fun a i => (a i).val
  have opt (a : A) : ∃ p, Phase.Opt (productDist d) (st a) q p := by
    apply Phase.gated_opt (productMetric m) le_total
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    exact productGate m _ (named r hr)
  let choices := (Finset.univ : Finset A).toList
  have mem (a : A) : a ∈ choices := by simp [choices]
  obtain ⟨a,_,min⟩ := Phase.gated_min_list le_total choices (List.ne_nil_of_mem (mem o))
    (fun a => (opt a).choose)
  obtain ⟨y,hy⟩ := (opt a).choose_spec.1
  refine ⟨_, ⟨_,_,hy⟩,?_⟩
  intro x z t h
  have legal : ∀ i, ∀ f ∈ q, ∀ y, f y → y i ∉ L i → ∀ b, f (Function.update y i b) := by
    intro i f hf y hfy hn b
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    obtain ⟨j,hj⟩ := hfy
    have ne : j ≠ i := by
      intro eq
      subst j
      apply hn
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hj⟩))
    exact ⟨j,by rw [Function.update_of_ne ne]; exact hj⟩
  obtain ⟨p,e,u,hp,path,pay⟩ := fix_list m h (fun i b => b ∈ L i)
    (fun i => ⟨_,deflt i⟩) legal (Finset.univ : Finset I).toList
  let b : A := fun i => ⟨p i,hp i (by simp)⟩
  exact (min b (mem b)).trans (((opt b).choose_spec.2 _ _ path).trans pay)

theorem weighted_free {Y : Type} [Nonempty Y] [Nonempty I]
    {D : Y → Y → ℝ} {w : I → ℝ} (m : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) (rs : List Y) :
    ∃ p, freeCost (weighted w D) serves rs p := by
  have eq : serves (I:=I) = (fun r : Y => productHit (X:=fun _ : I => Y) (fun _ => [r])) := by
    funext r y
    simp [serves,productHit]
  rw [eq]
  exact product_free (X:=fun _ : I => Y) (d:=fun i x y => w i * D x y)
    (fun i => scaled_laws m (pos i)) (U:=fun r _ => [r])
    (fun r _ => ⟨Classical.arbitrary I,r,by simp⟩)

end Online
