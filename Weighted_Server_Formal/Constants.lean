import Std

/-!
Exact cross-products for the tuned strict transformation. No float,
division, approximate logarithm, or external evaluator is used.
-/
namespace Ratios

/-- Numerator of 25(m+1)^2 (2(m+1)/(m−1))^(m−1) (2+5c/4). -/
def num (c m : Nat) := 25*(m+1)^2*(2*(m+1))^(m-1)*(8+5*c)
def den (m : Nat) := 4*(m-1)^(m-1)
def rho : Nat := 44800
def ct : Nat := 2*(8*3)*rho
def rt : Nat := 17203212800
def ca : Nat := 1+8*rt
def cp : Nat := 8*(8*5)*ca
def rp : Nat := 4013165482013305800
def co : Nat := 8*rp
def upper : Nat := 185*22^2*2^20*(2+10*rp)

theorem exact_ratios :
    num 4 3 = rho * den 3 ∧ ct = 48*rho ∧ num ct 3 = rt * den 3 ∧
    ca = 137625702401 ∧ 4*rho ≤ ca ∧ cp = 320*ca ∧
    num cp 5 = rp * den 5 ∧ 24*ca ≤ rp ∧ 48*14*ca ≤ co ∧
    0 < den 21 ∧ num co 21 < upper * den 21 ∧ upper < 2^102 := by decide

/-- The three start-up inequalities, after the candidate and doubling
charges, absorb all free-start costs with one common coefficient. -/
theorem bypass (opt free sum : Nat) (splice : free ≤ sum) :
    8*3*(rho*(opt+2*free)) ≤ ct*(opt+sum) := by
  unfold ct rho
  omega

theorem sides (opt free sum : Nat) (splice : free ≤ 2*sum) :
    8*(8*5*ca)*opt + 2*(8*5*ca)*free ≤ cp*(opt+sum) := by
  unfold cp ca rt
  omega

theorem outer (opt free sum : Nat) (splice : free ≤ 14*sum) :
    8*rp*opt + 2*(8*3*ca)*free ≤ co*(opt+sum) := by
  unfold co ca rt rp
  omega

/-- Rational certificate for the strict numerical bound. -/
theorem ratio (alg opt : Nat) (ss : alg * den 21 ≤ num co 21 * opt) :
    alg ≤ upper * opt ∧ upper < 2^102 := by
  have h : num co 21 ≤ upper * den 21 := by decide
  have H := Nat.le_trans ss (Nat.mul_le_mul_right opt h)
  rw [Nat.mul_right_comm] at H
  exact ⟨Nat.le_of_mul_le_mul_right H (by decide), by decide⟩

end Ratios

namespace Ratios
/-- Clear denominators in the phase accounting inequality.
L = 1/λ and X = x/y. After cancelling 2X and c, the target is
  ((L^2-1)X + 2L^2) / (L(L-2)) ≤ 5X/4.
Adding 4x to both sides avoids a truncated subtraction on the left. -/
theorem phase_factor (L x y : Nat) (lo : 15 ≤ L) (scale : 225*y ≤ x) :
    4*(L^2*x + 2*L^2*y) ≤ 5*(L*(L-2))*x + 4*x := by
  have a := Nat.mul_le_mul_left L lo
  have b : 50*L ≤ 4*(L*L) := by rw [Nat.mul_comm L 15] at a;omega
  have c : 8*(L*L)*y ≤ 1*(L*L)*x/5 := by
    have u := Nat.mul_le_mul_left (L*L) scale
    rw [Nat.mul_left_comm (L*L) 225] at u
    rw [Nat.one_mul, Nat.mul_assoc]
    omega
  have d := Nat.mul_le_mul_right x b
  have zz : L*(L-2) + L*2 = L*L := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 2 ≤ L)]
  have e := congrArg (fun z => z*x) zz
  simp only [Nat.add_mul] at e
  rw [Nat.mul_comm L 2,Nat.mul_assoc 2] at e
  rw [Nat.mul_assoc 50, Nat.mul_assoc 4] at d
  rw [Nat.pow_two, Nat.mul_assoc 5, Nat.mul_assoc 2]
  rw [Nat.mul_assoc 8, Nat.one_mul] at c
  omega

end Ratios
