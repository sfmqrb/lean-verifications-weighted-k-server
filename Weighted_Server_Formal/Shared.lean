import Candidates
import AnchorDefs
import TargetBudget
import OnlineCombine
import Mathlib.Tactic.FinCases
noncomputable section
namespace PairBridge
open ServerCover Online Candidates
open scoped Classical

namespace Shared
variable {X : Type}

private theorem single_aux {d : X → X → ℝ} (m : Phase.DistLaws d)
    {x y : X} {vs : List (X → Prop)} {t : ℝ}
    (path : Phase.Path d x vs y t) (rs : List X)
    (e : vs = rs.map (fun r a => a = r)) : walk d x rs ≤ t := by
  induction path generalizing rs with
  | idle =>
    cases rs with
    | nil => exact le_rfl
    | cons => simp at e
  | move _ ih => exact (walk_triangle m _ _ rs).trans (add_le_add_left (ih _ e) _)
  | @hit a _ _ _ _ h _ ih =>
    cases rs with
    | nil => simp at e
    | cons b bs =>
      obtain ⟨rfl,ht⟩ := List.cons.inj e
      change a = b at h
      rw [walk,h,m.zero,zero_add]
      exact h ▸ ih bs ht

theorem extract_axis {S : Type} {d : S → S → ℝ} {hit : X → S → Prop}
    {x y : S} {rs : List X} {t : ℝ} (D : Transfer.Dist X ℝ) (metric : Phase.DistLaws d)
    (path : Phase.Path d x (rs.map hit) y t) (f : S → X) (keep : X → Bool)
    (lip : ∀ a b, D.d (f a) (f b) ≤ d a b)
    (forced : ∀ r p, d x p ≤ t → hit r p → keep r → f p = r) :
    length D.d (rs.filter keep) ≤ t := by
  obtain ⟨z,p,pay⟩ := project (e:=D.d) (target:=fun r a => a = r) metric f keep lip path rs rfl forced
  have cheap := (single_aux (dLaws D) p _ rfl).trans pay
  have short (l : List X) : length D.d l ≤ walk D.d (f x) l := by
    have eq (a : X) (s : List X) : length D.d (a::s) = walk D.d a s := by
      induction s generalizing a with
      | nil => rfl
      | cons y ys ih => rw [length,walk,ih]
    rw [←eq,←head_cost _ D.zero]
    exact le_add_of_nonneg_left ((dLaws D).nn _ _)
  exact (short _).trans cheap

variable (D : Transfer.Dist X ℝ) (v u : ℝ) (E : X → Label → Prop) (O : State X) (B : ℝ)
def marked (x : X) : Bool := decide (Anchor.active D v u E O B x)

/-- The three possible charges of the light-heavy pair lemma. The separation
test on the two starting points absorbs the benchmark cost before projecting
a coordinate. Thus no choice of a particular meeting time is needed. -/
theorem choice (hv : 1 ≤ v) (hu : v ≤ u) (j : Label)
    (radius : ∀ r, Anchor.active D v u E O B r → E r j →
       price 1 v u j * D.d (O j) r ≤ 3 * B)
    {x y : PairBridge.Pair X} {rs : List X} {β : ℝ}
    (p : Phase.Path (pairDist D 1 v u .L j) x (rs.map (hit2S E .L j)) y β) :
    length D.d (rs.filter (near D O B)) ≤ β ∨
    length D.d (rs.filter (marked D v u E O B)) ≤ β ∨
    ∃ t, Phase.Path (pairDist D 1 v u .L j) (tuple (O .L) (O j))
        (rs.map (hit2S E .L j)) y t ∧ t ≤ 4*B+3*β := by
  have m := pair_laws D 1 v u zero_le_one hv hu .L j
  have nn := (dLaws D).nn
  have w := price_min 1 v u hv hu j
  let d := pairDist D 1 v u .L j
  have light (a b : PairBridge.Pair X) : D.d (a false) (b false) ≤ d a b := by
    change _ ≤ 1 * D.d (a false) (b false) + price 1 v u j * D.d (a true) (b true)
    rw [one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans w) (nn _ _))
  have heavy (a b : PairBridge.Pair X) : price 1 v u j * D.d (a true) (b true) ≤ d a b :=
    le_add_of_nonneg_left (mul_nonneg zero_le_one (nn _ _))
  by_cases a : D.d (O .L) (x false) ≤ B+β
  · by_cases b : price 1 v u j * D.d (O j) (x true) ≤ 3*B+β
    · right; right
      refine ⟨_,.move p,?_⟩
      change 1*D.d (O .L) (x false) + price 1 v u j * D.d (O j) (x true) + β ≤ _
      linarith only [a,b]
    right; left
    refine extract_axis D m p (fun q => q false) _ light ?_
    intro r q cost hit keep
    rcases hit with h|⟨e,h⟩
    · exact h.1
    have hx := radius r (of_decide_eq_true keep) h
    have hx' := (heavy x q).trans cost
    rw [e] at hx'
    apply False.elim
    apply b
    rw [D.sym (x true) r] at hx'
    have tri := mul_le_mul_of_nonneg_left (D.tri (O j) r (x true)) (zero_le_one.trans w)
    rw [mul_add] at tri
    exact tri.trans (add_le_add hx hx')
  left
  refine extract_axis D m p (fun q => q true) _
    (fun s t => (le_mul_of_one_le_left (nn _ _) w).trans (heavy s t)) ?_
  intro r q cost hit keep
  rcases hit with ⟨e,_⟩|h
  · have hx := (light x q).trans cost
    rw [e,D.sym] at hx
    exact False.elim (a ((D.tri _ r _).trans (add_le_add (of_decide_eq_true keep) hx)))
  exact h.1

end Shared
end PairBridge
