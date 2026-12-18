import SharedExact
import HeavyPair

noncomputable section
namespace PairBridge
open ServerCover Online Candidates HeavyPair
open scoped Classical
variable {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ)

/-- Proposition 6.2 in the form used by the two budget promises. -/
def AnchorBound : Prop :=
  ∀ (E : X → Label → Prop) (O : State X) (B : ℝ),
    (∀ r, E r .L) → 0 < B →
    ∃ A : Strategy X (State X), Valid (hit3S E) (fun _ => True) O A ∧
      ∀ rs P, Phase.Opt (three D 1 v u) O (rs.map (hit3S E)) P → P ≤ B →
      cost (three D 1 v u) A rs ≤
        137625702401 * (B + length D.d (rs.filter (Shared.marked D v u E O B)))

namespace Shared
variable (E : X → Label → Prop) (O : State X) (B : ℝ)
    {rs : List X} {P β : ℝ}

def PairPay (a b : Label) (A : Strategy X (State X)) :=
  ∀ rs y t, Phase.Path (pairDist D 1 v u a b) (tuple (O a) (O b))
        (rs.map (hit2S E a b)) y t →
        cost (three D 1 v u) A rs ≤ 44800 * t

def Paid (A : Strategy X (State X)) (alive : List X → Prop) (rs : List X) (t : ℝ) :=
  alive rs ∧ cost (three D 1 v u) A rs ≤ t

theorem below (hv : 1 ≤ v) (hu : v ≤ u) {a b : Label} {A : Strategy X (State X)}
    (pay : PairPay D v u E O a b A) {t : ℝ} (good : affordable D v u E O rs a b t)
    (small : 44800*t ≤ 137625702401*(B+β)) :
    Paid D v u A (live E a b) rs (137625702401*(B+β)) := by
  obtain ⟨y,s,p,h⟩ := good
  exact ⟨pair_live D v u E hv hu a b p, (pay rs y s p).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 44800)).trans small)⟩

theorem light_choice (hv : 1 ≤ v) (hu : v ≤ u) (bp : 0 < B) (j : Label)
    (radius : ∀ r, Anchor.active D v u E O B r → E r j →
       price 1 v u j * D.d (O j) r ≤ 3 * B)
    {Q A T : Strategy X (State X)}
    (q : splitLive D E O B rs ∧ cost (three D 1 v u) Q rs ≤
      44800*B+B+length D.d (rs.filter (near D O B)))
    (a : cost (three D 1 v u) A rs ≤
      137625702401 * (B + length D.d (rs.filter (marked D v u E O B))))
    (tp : PairPay D v u E O .L j T)
    {s z : PairBridge.Pair X}
    (p : Phase.Path (pairDist D 1 v u .L j) s (rs.map (hit2S E .L j)) z β) :
    Paid D v u A (fun _ => True) rs (137625702401*(B+β)) ∨
    Paid D v u Q (splitLive D E O B) rs (137625702401*(B+β)) ∨
    Paid D v u T (live E .L j) rs (137625702401*(B+β)) := by
  have m := pair_laws D 1 v u zero_le_one hv hu .L j
  have bn := (m.nn _ _).trans (p.direct m)
  rcases choice_exact D v u E O B hv hu j radius p with h|h|⟨t,move,le⟩
  · exact Or.inr (Or.inl ⟨q.1,by linarith only [q.2,h,bp,bn]⟩)
  · exact Or.inl ⟨trivial,by linarith only [a,h]⟩
  · exact Or.inr (Or.inr (below D v u E O B hv hu tp ⟨z,t,move,le⟩ (by linarith only [bp,bn])))

theorem side_radius (hv : 1 ≤ v) (hu : v ≤ u)
    (dis : ∀ r, ¬(E r .H2 ∧ E r .H3)) (j : Label) (heavy : j ≠ .L) (r : X)
    (active : Anchor.active D v u E O B r) (ej : E r j) :
    price 1 v u j * D.d (O j) r ≤ 3 * B := by
  have aux : price 1 v u j * D.d (O j) r ≤ B := by
    rcases active with ⟨h,e⟩|⟨h,e⟩ <;> cases j
    · contradiction
    · exact h
    · exact (dis r ⟨e,ej⟩).elim
    · contradiction
    · exact (dis r ⟨ej,e⟩).elim
    · exact h
  have nn := (coord_laws D v u hv hu j).nn (O j) r
  unfold coord at nn
  linarith only [aux,nn]

theorem near_radius (hv : 1 ≤ v) (hu : v ≤ u) (bp : 0 < B)
    (close : v*u*D.d (O .H2) (O .H3) ≤ (v+u)*B) (r : X)
    (active : Anchor.active D v u E O B r) (_ : E r .H2) :
    price 1 v u .H2 * D.d (O .H2) r ≤ 3*B := by
  change v * _ ≤ _
  rcases active with ⟨h,_⟩|⟨h,_⟩
  · linarith only [h,bp]
  have x := mul_le_mul_of_nonneg_left (D.tri (O .H2) (O .H3) r) (zero_le_one.trans hv)
  have y := mul_le_mul_of_nonneg_right hu ((dLaws D).nn (O .H3) r)
  have z : v * D.d (O .H2) (O .H3) ≤ 2*B := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (hv.trans hu))
    nlinarith only [close, mul_le_mul_of_nonneg_right hu bp.le]
  linarith only [x,y,z,h]

end Shared
end PairBridge
