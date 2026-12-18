import SideBudget
import TargetBudget
import Transform

/-!
Discharging the two budget estimates is enough to prove Theorem 1.1.
This file supplies the regularity, minimum costs, disjoint-side reduction,
all competitive transformations and constants, and scaling of weights.
-/
noncomputable section
namespace PairBridge
open ServerCover Online
variable {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ) (hv : 1 ≤ v) (vu : v ≤ u)

theorem side_ratio : RSS (320*137625702401) 5 = 4013165482013305800 := by
  norm_num [RSS]

theorem final_ratio : RSS (8*4013165482013305800) 21 < 2^102 := by
  norm_num [RSS]

theorem final_pos : 0 < RSS (8*4013165482013305800) 21 := by
  norm_num [RSS]

include hv vu in
theorem sides {eligible : X → Label → Prop}
    (light : ∀ x, eligible x .L) (unique : ∀ x, ¬(eligible x .H2 ∧ eligible x .H3))
    (budget : SideBudget D v u eligible) :
    Competitive (three D 1 v u) (hit3S eligible) (fun _ => True) 4013165482013305800 := by
  have metric := three_laws D 1 v u zero_le_one (zero_le_one.trans hv)
    (zero_le_one.trans (hv.trans vu))
  have reg := side_regular D 1 v u zero_le_one hv vu light
  rw [←side_ratio]
  apply transform metric all_closed reg (by decide) (by norm_num)
  intro O
  letI : Nonempty X := ⟨O .L⟩
  choose β attained using side_exists D 1 v u zero_le_one hv vu light
  have nonneg (rs : List X) (_ : True) : 0 ≤ β rs :=
    side_nn D 1 v u zero_le_one hv vu (attained rs)
  have super (rs ts : List X) (_ : True) : β rs + β ts ≤ β (rs ++ ts) :=
    side_super D 1 v u (attained rs) (attained ts) (attained _)
  have bounded : ByBudget (three D 1 v u) (hit3S eligible) (fun _ => True)
      O β (40*137625702401) (40*137625702401) := by
    intro B hb
    obtain ⟨A,hA,pay⟩ := budget O B hb
    refine ⟨A,⟨hA.1,fun t r h => hA.2 _ _ h.2⟩,?_⟩
    intro rs _ P opt le
    rw [←mul_add]
    exact pay rs P (β rs) opt le (attained rs)
  obtain ⟨A,hA,pay⟩ := doubling metric all_closed reg O β (by norm_num) (by norm_num)
    nonneg super bounded
  refine ⟨A,hA,?_⟩
  intro rs h P F opt free z ind
  have bound := splice5_cost D 1 v u zero_le_one hv vu light unique free ind (attained rs)
  linarith only [pay rs h P opt,bound,nonneg rs h]

private theorem walk_visit {S : Type} {d : S → S → ℝ} (metric : Phase.DistLaws d)
    (O z : S) (ts : List S) (hz : z ∈ ts) : d O z ≤ walk d O ts := by
  induction ts generalizing O with
  | nil => cases hz
  | cons x xs ih =>
    rw [walk]
    rcases List.mem_cons.mp hz with h|h
    · subst x
      exact le_add_of_nonneg_right (walk_nonneg metric _ _)
    · exact (metric.tri _ x _).trans (add_le_add_left (ih x h) _)

def balls (O : State X) (B : ℝ) (r : X) : Label → Prop
  | .L => True
  | .H2 => v * D.d (O .H2) r ≤ B
  | .H3 => u * D.d (O .H3) r ≤ B

include hv vu in
theorem far_sides (O : State X) (B : ℝ)
    (far : (v+u)*B < v*u*D.d (O .H2) (O .H3)) :
    ∀ r, ¬(balls D v u O B r .H2 ∧ balls D v u O B r .H3) := by
  have vp := zero_le_one.trans hv
  have up := vp.trans vu
  rintro r ⟨h2,h3⟩
  have tri := D.tri (O .H2) r (O .H3)
  rw [D.sym r (O .H3)] at tri
  simp only [balls] at h2 h3
  linarith only [far,mul_le_mul_of_nonneg_left tri (mul_nonneg vp up),
    mul_le_mul_of_nonneg_left h2 up,mul_le_mul_of_nonneg_left h3 vp]

include hv vu in
theorem ball_transfer (O : State X) (B : ℝ) (rs : List X) (P Q : ℝ)
    (opt : Phase.Opt (three D 1 v u) O (rs.map serves) P)
    (le : P ≤ B)
    (side : Phase.Opt (three D 1 v u) O (rs.map (hit3S (balls D v u O B))) Q) : Q ≤ P := by
  have vp := zero_le_one.trans hv
  have up := vp.trans vu
  have metric := three_laws D 1 v u zero_le_one vp up
  obtain ⟨e,path⟩ := opt.1
  obtain ⟨p,served,pay⟩ := path_states metric path
  have legal (i : Nat) (hi : i < rs.length) :
      hit3S (balls D v u O B) rs[i] (p i) := by
    obtain ⟨a,eq⟩ := served i hi
    refine ⟨a,eq,?_⟩
    have bound := (walk_visit metric O (p i) _ (List.mem_append_left [e]
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))).trans (pay.trans le)
    rw [←eq]
    have nn1 := RealSplice.distance_nonnegative D (O .L) (p i .L)
    have nn2 := mul_nonneg vp (RealSplice.distance_nonnegative D (O .H2) (p i .H2))
    have nn3 := mul_nonneg up (RealSplice.distance_nonnegative D (O .H3) (p i .H3))
    unfold three at bound
    cases a with
    | L => trivial
    | H2 => simp only [balls]; linarith only [bound,nn1,nn3]
    | H3 => simp only [balls]; linarith only [bound,nn1,nn2]
  exact (side.2 e _ (states_path O e legal)).trans pay

include hv vu in
theorem two_cases (side : ∀ eligible : X → Label → Prop, (∀ x, eligible x .L) →
      (∀ x, ¬ (eligible x .H2 ∧ eligible x .H3)) → SideBudget D v u eligible)
    (near : NearBudget D v u) (O : State X) (β : List X → ℝ)
    (attained : ∀ rs, freeCost (two D 1 v) serves rs (β rs)) :
    ByBudget (three D 1 v u) serves (fun _ => True) O β
      4013165482013305800 (24*137625702401) := by
  intro B hb
  by_cases h : v*u*D.d (O .H2) (O .H3) ≤ (v+u)*B
  · obtain ⟨A,valid,pay⟩ := near O B hb h
    rw [unrestricted] at valid pay
    refine ⟨A,⟨valid.1,fun _ _ ht => valid.2 _ _ ht.2⟩,?_⟩
    intro rs _ P opt le
    linarith only [hb,pay rs P (β rs) opt le (attained rs)]
  · let eligible := balls D v u O B
    have light : ∀ r, eligible r .L := fun _ => trivial
    have unique := far_sides D v u hv vu O B (lt_of_not_ge h)
    obtain ⟨A,valid,pay⟩ := sides D v u hv vu light unique (side eligible light unique) O
    refine ⟨A,⟨valid.1,?_⟩,?_⟩
    · intro rs r _
      obtain ⟨a,eq,_⟩ := valid.2 rs r trivial
      exact ⟨a,eq⟩
    intro rs _ P opt le
    obtain ⟨Q,sideOpt⟩ := (side_regular D 1 v u zero_le_one hv vu light O rs trivial).1
    have step := ball_transfer D v u hv vu O B rs P Q opt le sideOpt
    obtain ⟨x,y,path⟩ := (attained rs).1
    have m := two_laws D 1 v zero_le_one (zero_le_one.trans hv)
    have nn := (m.nn x y).trans (path.direct m)
    linarith only [nn,le,step,pay rs trivial Q sideOpt]

include hv vu in
theorem normalized (side : ∀ eligible : X → Label → Prop, (∀ x, eligible x .L) →
      (∀ x, ¬ (eligible x .H2 ∧ eligible x .H3)) → SideBudget D v u eligible)
    (near : NearBudget D v u) :
    Competitive (three D 1 v u) serves (fun _ => True) (RSS (8*4013165482013305800) 21) := by
  have metric := three_laws D 1 v u zero_le_one (zero_le_one.trans hv)
    (zero_le_one.trans (hv.trans vu))
  have reg := three_regular D 1 v u zero_le_one hv vu
  apply transform metric all_closed reg (by decide) (by norm_num)
  intro O
  letI : Nonempty X := ⟨O .L⟩
  choose β attained using free_pair_exists D 1 v zero_le_one hv
  have nonneg (rs : List X) (_ : True) : 0 ≤ β rs := by
    obtain ⟨x,y,path⟩ := (attained rs).1
    have m := two_laws D 1 v zero_le_one (zero_le_one.trans hv)
    exact (m.nn x y).trans (path.direct m)
  have super (rs ts : List X) (_ : True) : β rs + β ts ≤ β (rs ++ ts) :=
    free_superadd (attained rs) (attained ts) (attained _)
  have bounded := two_cases D v u hv vu side near O β attained
  obtain ⟨A,hA,pay⟩ := doubling metric all_closed reg O β (by norm_num) (by norm_num)
    nonneg super bounded
  refine ⟨A,hA,?_⟩
  intro rs h P F opt free z ind
  have bound := splice21_cost D 1 v u zero_le_one hv vu free ind (attained rs)
  linarith only [pay rs h P opt,bound,nonneg rs h]

private theorem path_scale {S : Type} {d e : S → S → ℝ} {w : ℝ}
    (eq : ∀ x y, d x y = w * e x y) {x y : S} {qs : List (S → Prop)} {P : ℝ}
    (h : Phase.Path d x qs y P) : ∃ Q, Phase.Path e x qs y Q ∧ P = w*Q := by
  induction h with
  | idle x => exact ⟨0,.idle x,(mul_zero _).symm⟩
  | @move x y z rs p _ ih =>
    obtain ⟨Q,path,fee⟩ := ih
    exact ⟨_,.move path,by rw [fee,eq,mul_add]⟩
  | hit hit _ ih =>
    obtain ⟨Q,path,fee⟩ := ih
    exact ⟨Q,.hit hit path,fee⟩

private theorem cost_scale {S R : Type} {d e : S → S → ℝ} {w : ℝ}
    (eq : ∀ x y, d x y = w * e x y) (A : Strategy R S) (rs : List R) :
    cost d A rs = w * cost e A rs := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton t r ih => rw [cost_snoc,cost_snoc,eq,ih,mul_add]

omit hv vu in
theorem three_result (w v u : ℝ) (hw : 0 < w) (wv : w ≤ v) (vu : v ≤ u)
    (side : ∀ v u : ℝ, 1 ≤ v → v ≤ u → ∀ eligible : X → Label → Prop,
       (∀ x, eligible x .L) → (∀ x, ¬ (eligible x .H2 ∧ eligible x .H3)) →
       SideBudget D v u eligible)
    (near : ∀ v u : ℝ, 1 ≤ v → v ≤ u → NearBudget D v u) :
    Competitive (three D w v u) serves (fun _ => True) (RSS (8*4013165482013305800) 21) := by
  have nv := (le_div_iff₀ hw).mpr (by simpa using wv : 1 * w ≤ v)
  have nu := div_le_div_of_nonneg_right vu hw.le
  have ready := normalized D (v/w) (u/w) nv nu (side _ _ nv nu) (near _ _ nv nu)
  have scaled (x y : State X) : three D w v u x y = w * three D 1 (v/w) (u/w) x y := by
    unfold three
    field_simp; ring
  intro O
  obtain ⟨A,valid,pay⟩ := ready O
  refine ⟨A,valid,?_⟩
  intro rs h P opt
  obtain ⟨z,path⟩ := opt.1
  obtain ⟨Q,path',e⟩ := path_scale scaled path
  obtain ⟨Q',best⟩ := (three_regular D 1 (v/w) (u/w) zero_le_one nv nu O rs h).1
  have le := (pay rs h Q' best).trans (mul_le_mul_of_nonneg_left (best.2 z Q path') final_pos.le)
  rw [e,cost_scale scaled,mul_left_comm (RSS _ _) w]
  exact mul_le_mul_of_nonneg_left le hw.le

end PairBridge
