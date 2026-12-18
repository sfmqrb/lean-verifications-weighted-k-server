import OnlinePhase
import Servers
noncomputable section
namespace Online
def RSS (c : ℝ) (m : ℕ) : ℝ :=
  25 * ((m:ℝ)+1)^2 * (2*((m:ℝ)+1)/((m:ℝ)-1))^(m-1) * (2+5/4*c)

private def scale (a : ℝ) (h : 0 ≤ a) : Phase.Scale ℝ where
  run x := a*x
  zero := mul_zero a
  add := mul_add a
  mono e := mul_le_mul_of_nonneg_left e h

private theorem scale_pow (a x : ℝ) (h : 0 ≤ a) (n : ℕ) :
    (scale a h).iter n x = a^n*x := by
  induction n generalizing x with
  | zero => simp [Phase.Scale.iter]
  | succ n ih => simp only [Phase.Scale.iter,ih,pow_succ,mul_assoc];rfl

private theorem simple {l g c X : ℝ} (hl : 0 < l) (small : l ≤ 1/15)
    (hc : 0 < c) (x : 225 ≤ X) (gg : g*(1-2*l) = c*(1-l)) :
    (2+g*(1+l))*X + 2*c/(1-2*l) ≤ X*(2+5/4*c) := by
  have pd : 0 < 1-2*l := by linarith
  have e : g*(1+l) ≤ 15/13*c := by
    apply le_of_mul_le_mul_right _ pd
    have e1 : g*(1+l)*(1-2*l) = c*(1-l^2) := by
      rw [show g*(1+l)*(1-2*l) = g*(1-2*l)*(1+l) by ring,gg]; ring
    rw [e1]
    nlinarith [mul_nonneg hc.le (sq_nonneg l), mul_le_mul_of_nonneg_left small hc.le]
  have e2 : 2*c/(1-2*l) ≤ 30/13*c := by
    rw [div_le_iff₀ pd]
    nlinarith [mul_le_mul_of_nonneg_left small hc.le]
  have xp : 0 ≤ X := by linarith
  nlinarith [mul_le_mul_of_nonneg_right e xp, mul_le_mul_of_nonneg_left x hc.le]

private theorem real_params (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hc : 1 ≤ c) :
    ∃ (a b l g : Phase.Scale ℝ), Phase.Laws a b l ∧
      (∀ v u, c*v ≤ c*u → v ≤ u) ∧ (∀ v, b (c*v) = c*b v) ∧
      (∀ v, g v + c*l v = c*v + b (g v)) ∧
      (∀ x y, l x ≤ l y → x ≤ y) ∧
      (∀ x y, x + Phase.twice (l y) ≤ y + Phase.twice (l x) → x ≤ y) ∧
      ∀ D : ℝ, 0 ≤ D → ∃ U J T, a.iter (m-1) (l U) = D ∧
        l J = Phase.twice U + g U ∧ T = Phase.twice (c*D) + Phase.twice (l T) ∧
        g U + J + T ≤ RSS c m * D := by
  let M : ℝ := m
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast hm
  have cp : 0 < c := by linarith
  let l := 1/(5*(M+1))
  let a := (M-1)/(2*(M+1))
  let g := c*(1-l)/(1-2*l)
  have lp : 0 < l := by dsimp [l]; positivity
  have ls : l ≤ 1/15 := by
    dsimp [l]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ap : 0 < a := div_pos (by linarith) (by positivity)
  have param : 2*a+10*l=1 := by
    have hp : M+1 ≠ 0 := by linarith
    dsimp [l,a]; field_simp; ring
  have dp : 0 < 1-2*l := by linarith
  have gp : 0 < g := div_pos (mul_pos cp (by linarith)) dp
  have gg : g*(1-2*l) = c*(1-l) := div_mul_cancel₀ _ dp.ne'
  refine ⟨scale a ap.le, scale (2*l) (by positivity),scale l lp.le,scale g gp.le,?_,
    fun _ _ h => le_of_mul_le_mul_left h cp,?_,?_,fun _ _ h => le_of_mul_le_mul_left h lp,?_,?_⟩
  · refine ⟨le_total, fun v w => ⟨v-w,sub_add_cancel _ _⟩,?_,?_,
        fun _ _ h => le_of_mul_le_mul_left h ap,?_⟩
    · intro w
      change a*(w+w) + 2*l*(w+w+(w+w)+w) = w
      nlinarith only [congrArg (fun x => x*w) param]
    · intro w; change 2*l*w = l*w + l*w; ring
    · intro w hw
      change w ≤ a*w
      exact le_mul_of_le_one_left hw (by linarith)
  · intro v; change 2*l*(c*v) = c*(2*l*v); ring
  · intro v; change g*v+c*(l*v) = c*v+2*l*(g*v)
    nlinarith only [congrArg (fun x => x*v) gg]
  · intro x y h
    change x+(l*y+l*y) ≤ y+(l*x+l*x) at h
    apply le_of_mul_le_mul_left _ dp
    linarith only [h]
  intro D hd
  let X := 1/(l^2 * a^(m-1))
  have ax : a^(m-1) ≤ 1 := pow_le_one₀ ap.le (by linarith)
  have xp : 225 ≤ X := by
    rw [show X = _ from rfl,le_div_iff₀ (by positivity : 0 < l^2 * a^(m-1))]
    have l2 : l^2 ≤ 1/225 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ax (sq_nonneg l)]
  have xeq : X = 25*(M+1)^2*(2*(M+1)/(M-1))^(m-1) := by
    dsimp [X,l,a]; rw [one_div,mul_inv,← inv_pow,inv_div,← inv_pow,inv_div]
    ring
  let U := l*X*D
  let J := (2+g)*X*D
  let T := 2*c/(1-2*l)*D
  refine ⟨U,J,T,?_,?_,?_,?_⟩
  · rw [scale_pow]
    change a^(m-1) * (l*U) = D
    dsimp [U,X]
    field_simp; ring
  · change l*J = U+U+g*U
    dsimp [U,J]; ring
  · change T = c*D+c*D+(l*T+l*T)
    have t : T*(1-2*l) = 2*c*D := by dsimp [T]; field_simp
    linarith only [t]
  · change g*U+J+T ≤ 25*(M+1)^2*(2*(M+1)/(M-1))^(m-1)*(2+5/4*c)*D
    rw [←xeq]
    convert mul_le_mul_of_nonneg_right (simple lp ls cp xp gg) hd using 1
    dsimp [U,J,T]; ring

theorem transform {S R : Type} {d : S → S → ℝ} {ok : List R → Prop} {hit : R → S → Prop}
    {m : ℕ} {c : ℝ} (metric : Phase.DistLaws d) (closed : Closed ok)
    (regular : Regular d hit ok) (hm : 2 ≤ m) (hc : 1 ≤ c) (copy : Startup d hit ok c m) :
    Competitive d hit ok (RSS c m) := by
  obtain ⟨a,b,l,g,laws,pos,comm,par,mono,contract,bill⟩ := real_params m hm c hc
  intro O
  obtain ⟨A,valid,paid⟩ := strict_online (c:=scale c (by linarith)) (gamma:=g)
    closed regular metric hm laws pos comm par mono contract copy O
  refine ⟨A,valid,?_⟩
  intro rs okrs D opt
  obtain ⟨z,p⟩ := opt.1
  obtain ⟨U,J,T,a1,a2,a3,bound⟩ := bill D ((metric.nn _ _).trans (p.direct metric))
  exact (paid rs okrs D opt U J T a1 a2 a3).trans bound
end Online
