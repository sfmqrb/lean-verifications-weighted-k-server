import Paper
import BypassTrace

/-! Direct statements of (2.1), Proposition 6.2 and Theorem 6.5.
They expose the same benchmarks and the same weighted route model
as the main theorems and require no auxiliary candidate hypotheses. -/
noncomputable section
namespace Paper
open PairBridge ServerCover Online
variable {X : Type} [MetricSpace X]

private theorem single_walk (x : Fin 1 → X) (ys : List (Fin 1 → X)) :
    walk (weighted (fun _ => 1) dist) x ys = walk dist (x 0) (ys.map (· 0)) := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,walk,walk,ih]
    simp [weighted]

theorem single_free [Nonempty X] (rs : List X) :
    FL dist 1 rs (PairBridge.length dist rs) := by
  have law := weighted_laws (metric X) (fun _ : Fin 1 => zero_le_one)
  apply (free_iff_route law).mpr
  constructor
  · let x := rs.headD (Classical.arbitrary X)
    refine ⟨fun _ => x,rs.map (fun r _ => r),?_,?_⟩
    · induction rs with
      | nil => exact .nil
      | cons r rs ih => exact .cons ⟨0,rfl⟩ ih
    · rw [single_walk,List.map_map]
      change walk dist x (rs.map id) = _
      rw [List.map_id]
      cases rs with
      | nil => rfl
      | cons r rs => simp only [x,List.headD_cons,walk,dist_self,zero_add,length_walk]
  · intro x ys h
    have z : ys.map (· 0) = rs := by
      induction h with
      | nil => rfl
      | cons e _ ih =>
        obtain ⟨i,eq⟩ := e
        rw [Subsingleton.elim i 0] at eq
        rw [List.map_cons,eq,ih]
    rw [single_walk,z]
    exact length_drop (metric X) _ _

theorem equation_2_1 {rs ts : List X} (h : rs.Sublist ts) :
    PairBridge.length dist rs ≤ PairBridge.length dist ts := by
  cases ts with
  | nil => simp [List.eq_nil_of_sublist_nil h]
  | cons a ts =>
    apply (length_drop (metric X) a rs).trans
    have k := By.walk_shortcut (metric X) a h
    rw [walk,dist_self,zero_add] at k
    rw [length_walk]
    exact k

theorem proposition_6_2 (v u : ℝ) (hv : 1 ≤ v) (hu : v ≤ u)
    (E : X → Label → Prop) (light : ∀ r, E r .L) (O : State X)
    (B : ℝ) (hb : 0 < B) :
    ∃ A : Strategy X (State X), Valid (hit3S E) (fun _ => True) O A ∧
      ∀ rs cs, List.Forall₂ (hit3S E) rs cs →
        walk (three (distance X) 1 v u) O cs ≤ B →
        ∃ F, FL dist 1 (rs.filter (Shared.marked (distance X) v u E O B)) F ∧
          cost (three (distance X) 1 v u) A rs ≤ (1+8*17203212800) * (B+F) := by
  haveI : Nonempty X := ⟨O .L⟩
  obtain ⟨A,ok,pay⟩ := anchor_bound (distance X) v u hv hu E O B light hb
  refine ⟨A,ok,?_⟩
  intro rs cs h bound
  obtain ⟨P,opt⟩ := (side_regular (distance X) 1 v u zero_le_one hv hu light O rs trivial).1
  have m := three_laws (distance X) 1 v u zero_le_one (zero_le_one.trans hv)
      (zero_le_one.trans (hv.trans hu))
  refine ⟨_,single_free _,?_⟩
  rw [show (1:ℝ)+8*17203212800 = 137625702401 by norm_num]
  exact pay rs P opt ((((opt_iff_route m).mp opt).2 cs h).trans bound)

theorem theorem_6_5 (v u : ℝ) (hv : 1 ≤ v) (hu : v ≤ u)
    (E : X → Label → Prop) (light : ∀ r, E r .L)
    (disjoint : ∀ r, ¬(E r .H2 ∧ E r .H3)) :
    Strict (three (distance X) 1 v u) (hit3S E) (RSS (320*137625702401) 5) := by
  rw [side_ratio]
  have m := three_laws (distance X) 1 v u zero_le_one (zero_le_one.trans hv)
      (zero_le_one.trans (hv.trans hu))
  apply (strict_iff m (side_regular (distance X) 1 v u zero_le_one hv hu light)
    (by norm_num)).mpr
  exact sides (distance X) v u hv hu light disjoint
    (side_budget (distance X) v u hv hu (anchor_bound (distance X) v u hv hu) E light disjoint)

end Paper
