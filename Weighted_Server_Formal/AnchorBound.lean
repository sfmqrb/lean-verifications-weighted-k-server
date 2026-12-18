import AnchorCompare

noncomputable section
namespace PairBridge.Anchor
open ServerCover Online
open scoped Classical
variable {X : Type}

theorem Env.compose_policy (E : Env X) (G : Strategy (Raw X) (Aux X))
    (hg : Valid hit legal E.start G)
    (pay : ∀ rs, legal rs → ∀ P, Phase.Opt E.auxD E.start (rs.map hit) P →
      cost E.auxD G rs ≤ 17203212800 * P) :
    Valid (hit3S E.elig) (fun _ => True) E.O (E.policy G) ∧
    ∀ rs P, Phase.Opt E.dist E.O (rs.map (hit3S E.elig)) P → P ≤ E.B →
      cost E.dist (E.policy G) rs ≤ 137625702401 * (E.B +
        length E.d (rs.filter (fun x => decide (E.A x)))) := by
  obtain ⟨valid,out⟩ := E.simulatePolicy G hg
  refine ⟨valid,?_⟩
  intro rs P opt small
  have good := E.good rs
  obtain ⟨q,hq⟩ := (By.regular E.x_laws E.y_laws Online.Star.metric_laws E.start (E.run rs).stream good.1).1
  have charge := pay _ good.1 q hq
  have compare := E.comparator opt small
  have online := (le_add_of_nonneg_right (E.nn _ _)).trans (out rs).base
  unfold Env.onlineCap at online
  linarith only [compare.1,compare.2 q hq,charge,online,small,good.2.2.2.2.1,(E.span_bound rs).1]

theorem Env.compose (E : Env X) (competitive : Competitive E.auxD hit legal 17203212800) :
    ∃ A, Valid (hit3S E.elig) (fun _ => True) E.O A ∧
    ∀ rs P, Phase.Opt E.dist E.O (rs.map (hit3S E.elig)) P → P ≤ E.B →
      cost E.dist A rs ≤ 137625702401 * (E.B +
        length E.d (rs.filter (fun x => decide (E.A x)))) := by
  obtain ⟨G,hg,pay⟩ := competitive E.start
  exact ⟨E.policy G,E.compose_policy G hg pay⟩

end PairBridge.Anchor
