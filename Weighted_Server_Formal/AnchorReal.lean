import AnchorBound
import AnchorTable

noncomputable section
namespace PairBridge.Anchor
open ServerCover Online
open scoped Classical
variable {X : Type}

namespace Env
open Online.Star

/-- On a fixed price table the observed-star policy induces an ordinary
policy on gap numbers. Two tables agreeing at all previously queried
gaps yield the very same result, even for words ending with a reset. -/
def ordinary (G : Strategy (Raw X) (Aux X)) (b : ℕ → Price) (rs : List (Request X)) :
    Config X := decode (G (rs.map (observe b)))

theorem ordinary_hidden (G : Strategy (Raw X) (Aux X)) (b b' : ℕ → Price)
    (rs : List (Request X)) (prices : ∀ r ∈ rs, ∀ g, bit r = some g → b g = b' g) :
    ordinary G b rs = ordinary G b' rs := by
  have eq : rs.map (observe b) = rs.map (observe b') := by
    apply List.map_congr_left
    intro r hr
    refine Prod.ext rfl ?_
    change embed b (bit r) = embed b' (bit r)
    cases e : bit r with
    | none => rfl
    | some g => simp [embed,prices r hr g e]
  simp only [ordinary,eq]

variable (E : Env X)

def UsesStar (G : Strategy (Raw X) (Aux X)) :=
  ∀ b : ℕ → Price,
    Valid serve Segment ((E.O .H2,E.O .H3),none) (ordinary G b) ∧
    ∀ rs, Segment rs →
      encode b (ordinary G b rs) = G (rs.map (observe b)) ∧
      cost (By.dist E.dx E.dy (distance b)) (ordinary G b) rs =
        cost E.auxD G (rs.map (observe b))

theorem uses_star (G : Strategy (Raw X) (Aux X))
    (hg : Valid Anchor.hit legal E.start G)
    (seen : ∀ rs, legal rs → Revealed (fun r => some (rb r)) none rs (G rs).2) :
    E.UsesStar G := by
  intro b
  have image (rs : List (Request X)) (h : Segment rs) :
      encode b (ordinary G b rs) = G (rs.map (observe b)) := by
    refine Prod.ext rfl ?_
    change embed b (forget (G (rs.map (observe b))).2) = (G (rs.map (observe b))).2
    rcases seen _ (observed b h) with z|⟨u,hu,eq⟩
    · rw [z]; rfl
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
      have e : embed b (bit r) = (G (rs.map (observe b))).2 := Option.some.inj eq
      rw [←e,forget_embed]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [ordinary,List.map_nil,hg.1]; rfl
  · intro rs r h
    have valid := observed b h
    rw [List.map_append,List.map_singleton] at valid
    simp only [ordinary,List.map_append,List.map_singleton]
    exact transfer b (hg.2 _ _ valid)
  · intro rs h
    refine ⟨image _ h,?_⟩
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      have prev := prev_segment h
      rw [cost_snoc,List.map_append,List.map_singleton,cost_snoc,ih prev,← lift_cost,
        image rs prev,image _ h,List.map_append,List.map_singleton]

/-- For each actual input the auxiliary run is an ordinary gap-star
run, with identical states under the isometric embedding and identical
cost. The table witness is used only for this statement, never by G. -/
theorem physical_run (G : Strategy (Raw X) (Aux X)) (hg : E.UsesStar G) (rs : List X) :
    ∃ b : ℕ → Price, ∃ ts : List (Request X), Full none (.reset 0 :: ts) ∧
      (E.run rs).stream = ts.map (observe b) ∧
      encode b (ordinary G b ts) = G (E.run rs).stream ∧
      cost (By.dist E.dx E.dy (distance b)) (ordinary G b) ts =
        cost E.auxD G (E.run rs).stream := by
  obtain ⟨b,eq⟩ := E.observation rs
  refine ⟨b,_,E.full rs,eq,?_⟩
  have h := (hg b).2 _ (E.segment rs)
  rw [←eq] at h
  exact h

/-- On every price table the gap-number policy has the literal bypass
guarantee from the prescribed start, including on partial gaps. -/
def StarBound (G : Strategy (Raw X) (Aux X)) :=
  ∀ (b : ℕ → Price) rs cs, Segment rs → List.Forall₂ serve rs cs →
    cost (By.dist E.dx E.dy (distance b)) (ordinary G b) rs ≤
      17203212800 * walk (By.dist E.dx E.dy (distance b)) ((E.O .H2,E.O .H3),none) cs

theorem star_bound (G : Strategy (Raw X) (Aux X)) (hg : E.UsesStar G)
    (pay : ∀ rs, legal rs → ∀ P, Phase.Opt E.auxD E.start (rs.map Anchor.hit) P →
      cost E.auxD G rs ≤ 17203212800 * P) : E.StarBound G := by
  intro b rs cs h hits
  have live : legal (rs.map (observe b)) := observed b h
  obtain ⟨D,opt⟩ := (By.regular E.x_laws E.y_laws metric_laws E.start _ live).1
  obtain ⟨_,path⟩ := lift_path E.dx E.dy b ((E.O .H2,E.O .H3),none) hits
  rw [((hg b).2 rs h).2]
  exact (pay _ live D opt).trans (mul_le_mul_of_nonneg_left (opt.2 _ _ path) (by norm_num))

/-- One revealed-information star strategy supplies the actual heavy and
light motions, on all requests. The bound alone depends on the budget. -/
theorem star_policy : ∃ G : Strategy (Raw X) (Aux X),
    E.UsesStar G ∧ E.StarBound G ∧ Valid (hit3S E.elig) (fun _ => True) E.O (E.policy G) ∧
    ∀ rs P, Phase.Opt E.dist E.O (rs.map (hit3S E.elig)) P → P ≤ E.B →
      cost E.dist (E.policy G) rs ≤ 137625702401 * (E.B +
        length E.d (rs.filter (fun x => decide (E.A x)))) := by
  obtain ⟨G,valid,seen,pay⟩ :=
    By.revealed E.x_laws E.y_laws Online.Star.metric_laws rx ry rb none E.start
  have physical := E.uses_star G valid (fun rs h => (seen rs h).2.2)
  exact ⟨G,physical,E.star_bound G physical pay,E.compose_policy G valid pay⟩

end Env

/-- Proposition 6.2 as a single online strategy valid on every input.
Only its cost bound is conditional on the budget. -/
theorem candidate {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ) (eligible : X → Label → Prop)
    (O : PairBridge.State X) (B : ℝ) (hv : 1 ≤ v) (hu : v ≤ u) (light : ∀ r, eligible r .L)
    (positive : 0 < B) :
    ∃ A, Online.Valid (hit3S eligible) (fun _ => True) O A ∧
      ∀ rs P, Phase.Opt (three D 1 v u) O (rs.map (hit3S eligible)) P → P ≤ B →
        Online.cost (three D 1 v u) A rs ≤
          137625702401 * (B + length D.d (rs.filter (fun x => decide (active D v u eligible O B x)))) := by
  let E : Env X := ⟨D,v,u,eligible,O,B,hv,hu,light,positive⟩
  obtain ⟨G,_,_,hc⟩ := E.star_policy
  exact ⟨E.policy G,hc⟩

end PairBridge.Anchor
