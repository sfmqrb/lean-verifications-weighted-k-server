import ProductFree
import Orbit
import Transform
import OnlineDoubling

noncomputable section
namespace Online
variable {I X : Type} [Fintype I] {w : I → ℝ} {D : X → X → ℝ}

def FL (D : X → X → ℝ) (n : ℕ) (rs : List X) (P : ℝ) :=
  freeCost (weighted (fun _ : Fin n => 1) D) serves rs P

/-- Same algorithm for all finite sequences, compared with the actual
offline optimum from O and an independently optimized free start. -/
def LightStartup (w : I → ℝ) (D : X → X → ℝ) (w₀ c : ℝ) : Prop :=
  ∀ O : I → X, ∃ A : Strategy X (I → X), Valid serves (fun _ => True) O A ∧
    ∀ rs P F, Phase.Opt (weighted w D) O (rs.map serves) P →
      FL D (Fintype.card I - 1) rs F → cost (weighted w D) A rs ≤ c * (P + w₀ * F)

theorem fl_exists [Nonempty X] (d : Phase.DistLaws D) {n : ℕ} (hn : 1 ≤ n) (rs : List X) :
    ∃ F, FL D n rs F := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact weighted_free d (fun _ => zero_le_one) rs

theorem free_nn {S R : Type} {e : S → S → ℝ} {hit : R → S → Prop} {rs : List R} {F : ℝ}
    (d : Phase.DistLaws e) (f : freeCost e hit rs F) : 0 ≤ F := by
  obtain ⟨x,y,p⟩ := f.1
  exact (d.nn _ _).trans (p.direct d)

theorem fl_nn (d : Phase.DistLaws D) {n : ℕ} {rs : List X} {F : ℝ} (f : FL D n rs F) : 0 ≤ F :=
  free_nn (weighted_laws d (fun _ => zero_le_one)) f

def SpliceEstimate (w : I → ℝ) (D : X → X → ℝ) (w₀ : ℝ) (m : ℕ) : Prop :=
  ∀ (rs : List X) (start last : ℕ → I → X) (bill : ℕ → ℝ),
    (∀ j < m, Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j)) →
    ∀ P, FL D (Fintype.card I-1) rs P →
    (∀ j < m, ∀ l < m, j < l → bill j + bill l < orbit w D (last j) (last l)) →
      w₀ * P ≤ Phase.sum bill m

theorem reduction {w₀ c : ℝ} {m : ℕ} (d : Phase.DistLaws D)
    (two : 2 ≤ Fintype.card I) (pos : ∀ i, 0 ≤ w i) (hc : 1 ≤ c) (hm : 2 ≤ m)
    (splice : SpliceEstimate w D w₀ m) (start : LightStartup w D w₀ c) :
    Competitive (weighted w D) serves (fun _ => True) (RSS c m) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  apply orbit_competitive all_closed
  apply transform (orbit_laws d pos) all_closed (orbit_regular d pos _) hm hc
  intro O
  haveI : Nonempty X := ⟨O (Classical.arbitrary I)⟩
  obtain ⟨A,valid,bound⟩ := start O
  refine ⟨A,valid,?_⟩
  intro rs _ P f opt fw v independent
  obtain ⟨F,hF⟩ := fl_exists d (show 1 ≤ Fintype.card I - 1 by omega) rs
  have hf := (orbit_free_iff d pos).mp fw
  choose q path using fun i => (hf (v i)).1
  have cheap := splice rs q v (fun i => f (v i)) (fun j _ => path j) F hF
    (fun j hj l hl lt => lt_of_not_ge (independent j l hj hl lt.ne))
  exact (orbit_project_cost _ _ _ _).trans ((bound rs P F (orbit_opt_iff.mp opt) hF).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left cheap _) (zero_le_one.trans hc)))

theorem startup_of_competitive {w₀ c : ℝ} (d : Phase.DistLaws D)
    (low : 0 < w₀) (hc : 1 ≤ c) (alg : Competitive (weighted w D) serves (fun _ => True) c) :
    LightStartup w D w₀ c := by
  intro O
  obtain ⟨A,valid,bound⟩ := alg O
  refine ⟨A,valid,fun rs P F opt f => (bound rs trivial P opt).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg low.le (fl_nn d f)))
    (zero_le_one.trans hc)

theorem heavyStart {U : ℝ} (d : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (many : 2 ≤ Fintype.card I) (u : 1 ≤ U)
    (budget : ∀ (O : I → X) (β : List X → ℝ),
      (∀ rs, FL D (Fintype.card I - 1) rs (β rs)) →
      let ℓ : ℝ := ↑(Fintype.card I - 1)
      ByBudget (weighted w D) serves (fun _ => True) O β (U * (ℓ*(2*ℓ+1))) U) :
    LightStartup w D 1 (8 * (↑(Fintype.card I - 1) : ℝ) * (2*↑(Fintype.card I - 1)+1) * U) := by
  intro O
  haveI : Nonempty I := ⟨h⟩
  haveI : Nonempty X := ⟨O h⟩
  have pos (i : I) := zero_le_one.trans (large i)
  have un : 0 ≤ U := zero_le_one.trans u
  choose β free using fl_exists d (show 1 ≤ Fintype.card I-1 by omega)
  obtain ⟨A,v,charge⟩ := doubling (weighted_laws d pos) all_closed (weighted_regular d pos) O β
    (a:=U * ((↑(Fintype.card I - 1) : ℝ)*(2*↑(Fintype.card I - 1)+1))) (b:=U)
    (by positivity) un (fun t _ => fl_nn d (free t))
    (fun x y _ => free_superadd (free x) (free y) (free (x++y))) (budget O β free)
  refine ⟨A,v,?_⟩
  intro rs P F o f
  apply (charge rs trivial P o).trans
  obtain ⟨x,y,p⟩ := f.1
  have cheaper := (free rs).2 x y F p
  have h1 : (1:ℝ) ≤ (↑(Fintype.card I - 1) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card I - 1 by omega)
  have h2 : 2*U ≤ 8 * (↑(Fintype.card I - 1) : ℝ) * (2*↑(Fintype.card I - 1)+1) * U := by
    apply mul_le_mul_of_nonneg_right _ un; nlinarith
  rw [one_mul, mul_add _ P F]
  apply add_le_add (le_of_eq (by ring))
  exact mul_le_mul h2 cheaper (fl_nn d (free rs)) (by positivity)
end Online
