import Product
import Servers
noncomputable section
namespace Online
variable {I X : Type} [Fintype I] [Nonempty I] {w : I → ℝ} {D : X → X → ℝ}
theorem scaled_laws (d : Phase.DistLaws D) {a : ℝ} (pos : 0 ≤ a) :
    Phase.DistLaws (fun x y => a * D x y) where
  nn x y := mul_nonneg pos (d.nn x y)
  zero x := by rw [d.zero,mul_zero]
  sym x y := by rw [d.sym]
  tri x y z := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left (d.tri _ _ _) pos

theorem weighted_gate (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) (r : X) :
    Phase.Gated (weighted w D) (serves r) := by
  have h := productGate (X:=fun _ : I => X) (d:=fun i x y => w i * D x y)
    (fun i => scaled_laws d (pos i)) (fun _ => [r]) ⟨Classical.arbitrary I,r,by simp⟩
  have eq : serves (I:=I) r = productHit (X:=fun _ : I => X) (fun _ => [r]) := by funext x; simp [serves,productHit]
  rw [eq]; exact h

theorem weighted_regular (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) :
    Regular (weighted w D) serves (fun _ => True) :=
  regular_of_gated (weighted_laws d pos) fun _ _ r _ => weighted_gate d pos r

theorem all_closed {R : Type} : Closed (fun _ : List R => True) :=
  ⟨trivial, fun _ _ _ => ⟨trivial,trivial⟩⟩

end Online
