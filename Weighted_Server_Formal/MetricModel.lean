import HeavyMain
import Game
import Mathlib.Topology.MetricSpace.Defs

noncomputable section
namespace Paper
open Online

theorem metric (X : Type) [MetricSpace X] : Phase.DistLaws (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩

theorem rss_lower {m : ℕ} {c : ℝ} (hm : 2 ≤ m) (hc : 1 ≤ c) : 1 ≤ RSS c m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have q : 1 ≤ 2*((m:ℝ)+1)/((m:ℝ)-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
      (one_le_pow₀ q)) (by linarith)

end Paper
