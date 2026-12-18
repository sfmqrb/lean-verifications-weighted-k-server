import LexBalance

namespace Online
/-- Use the explicit lexicographic replay of Bal on genuine metrics.
The general strict transformation also covers pseudometrics. -/
theorem two_competitive {X Y R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ}
    {rx : R → Option X} {ry : R → Option Y} {ok : List R → Prop}
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (closed : Closed ok)
    (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r, ry r) ≠ (none,none)) :
    Competitive (Pair.dist dx dy) (Pair.hit rx ry) ok 44800 := by
  by_cases sep : (∀ x y, dx x y = 0 → x = y) ∧ (∀ x y, dy x y = 0 → x = y)
  · intro O
    exact ⟨LexBalance.policy mx my rx ry O,
      LexBalance.competitive mx my sep.1 sep.2 closed named O⟩
  have hc : RSS 4 3 = 44800 := by norm_num [RSS]
  rw [← hc]
  exact transform (Pair.metric mx my) closed (Pair.regular mx my named)
    (by decide) (by norm_num) (Pair.startup mx my named)
end Online
