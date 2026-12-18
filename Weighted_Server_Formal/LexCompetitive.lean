import LexReplay
import Transform

/-!
Exact, lexicographically tie-broken strict transformation for m = 3,
the value used in both applications in Section 5. The choices of lambda,
alpha, beta and gamma are fixed before any requests arrive.
-/
noncomputable section
namespace Online.LexJump
open Phase Restart

def mulScale (a : ℝ) (h : 0 ≤ a) : Scale ℝ :=
  ⟨(a * ·),mul_zero _, mul_add _,fun e => mul_le_mul_of_nonneg_left e h⟩

def lam := mulScale (1/20) (by norm_num)
def alpha := mulScale (1/4) (by norm_num)
def beta := mulScale (1/10) (by norm_num)
def factor (c : ℝ) (hc : 1 ≤ c) := mulScale c (by linarith)
def gamma (c : ℝ) (hc : 1 ≤ c) := mulScale (19*c/18) (by linarith)

theorem laws3 : Laws alpha beta lam := by
  refine ⟨le_total,fun x y => ⟨x-y,sub_add_cancel _ _⟩,?_,?_,?_,?_⟩
  · intro x
    change 1/4*(x+x)+1/10*(x+x+(x+x)+x) = x
    ring
  · intro x
    change 1/10*x = 1/20*x + 1/20*x
    ring
  · intro x y h
    change 1/4*x ≤ 1/4*y at h
    linarith
  · intro x h
    change x ≤ 1/4*x
    linarith

variable {I R : Type} {X : I → Type} [Fintype I] [LinearOrder I]
  {U : R → Names X} {d : Space X} {ok : List R → Prop}
  {A : State X → Strategy R (State X)} {c : ℝ}

def transformed (U : R → Names X) (d : Space X) (c : ℝ) (hc : 1 ≤ c)
    (A : State X → Strategy R (State X)) (O : State X) :=
  point A ∘ run U d O lam (gamma c hc) A

/-- The actual replay from Remark 2.3, with explicit c,3 parameters,
achieves the displayed strict bound of the transformation theorem. -/
theorem m3 (m : ∀ i, DistLaws (d i))
    (sep : ∀ x y, productDist d x y = 0 → x = y)
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i)
    (hc : 1 ≤ c) (copy : Copy (productDist d) (serves U) ok (factor c hc) 3 A)
    (O : State X) :
    Valid (serves U) ok O (transformed U d c hc A O) ∧
    ∀ rs, ok rs → ∀ D, Opt (productDist d) O (rs.map (serves U)) D →
      cost (productDist d) (transformed U d c hc A O) rs ≤ RSS c 3 * D := by
  let γ := gamma c hc
  let M := run U d O lam γ A
  obtain ⟨valid,_,all⟩ := run_correct m sep closed named laws3 copy O γ
  refine ⟨valid,?_⟩
  intro rs h D whole
  obtain ⟨safe,price⟩ := all rs h
  obtain ⟨P,hP,accept⟩ := safe.current
  let live : History.Frame (State X) ℝ :=
    ⟨(M rs).block.map (serves U),P,0,cost (productDist d) (A (M rs).key.start) (M rs).block,
      point A (M rs),fun _ => 0⟩
  have paid : History.Paid (productDist d) γ (M rs).key live := ⟨hP,accept⟩
  have wh : Opt (productDist d) O ((M rs).key.pref ++ live.block) D := by
    have dec := congrArg (List.map (serves U)) safe.decomp
    rw [List.map_append, ←safe.pref] at dec
    rw [dec] at whole
    exact whole
  have cp : 0 < c := by linarith
  have cd : 0 ≤ c * D := by
    obtain ⟨z,p⟩ := whole.1
    exact mul_nonneg cp.le (((productMetric m).nn _ _).trans (p.direct (productMetric m)))
  let B := 320*D
  let J := 20*(2*B + γ B)
  let T := 20/9*c*D
  unfold transformed
  rw [price]
  apply le_trans (b:=γ B + J + T)
  · apply safe.past.bound safe.based paid laws3 (productMetric m) (fun _ _ => le_antisymm)
      (by decide) _ _ _ _ _ _ _ _ wh
    · exact fun _ _ h => le_of_mul_le_mul_left h cp
    · intro x
      change 1/10*(c*x) = c*(1/10*x)
      ring
    · intro x
      change 19*c/18*x+c*(1/20*x) = c*x+1/10*(19*c/18*x)
      ring
    · intro x y h
      change 1/20*x ≤ 1/20*y at h
      linarith
    · intro x y h
      change x+(1/20*y+1/20*y) ≤ y+(1/20*x+1/20*x) at h
      linarith
    · change 1/4*(1/4*(1/20*B)) = D
      unfold B
      ring
    · change 1/20*J = B+B+γ B
      unfold J
      ring
    · change T = c*D+c*D+(1/20*T+1/20*T)
      unfold T
      ring
  · change 19*c/18*B + 20*(2*B+19*c/18*B) + T ≤ RSS c 3 * D
    norm_num [RSS,B,T]
    linarith only [cd]

end Online.LexJump
