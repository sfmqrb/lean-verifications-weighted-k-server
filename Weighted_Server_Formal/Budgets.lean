import Envelope
import Pools
import ThreeResult

noncomputable section
namespace PairBridge
open Online ServerCover Shared Candidates HeavyPair
open scoped Classical
variable {X : Type} (D : Transfer.Dist X ℝ) (v u : ℝ)

theorem near_budget (hv : 1 ≤ v) (hu : v ≤ u)
    (candidates : AnchorBound D v u) : NearBudget D v u := by
  intro O B bp close
  let E := fun (_ : X) (_ : Label) => True
  have light : ∀ r, E r .L := fun _ => trivial
  obtain ⟨A,va,pa⟩ := candidates E O B light bp
  obtain ⟨Q,vq,pq⟩ := splitCandidate D v u E O B hv hu light
  obtain ⟨T,vt,pt⟩ := pairCandidate D v u E O hv hu .L .H2 (by decide)
  obtain ⟨C,vc,pay⟩ := combineThree (three_laws D 1 v u zero_le_one
    (zero_le_one.trans hv) (zero_le_one.trans (hv.trans hu))) va (fun _ _ _ => trivial)
    vq (splitLive_perm _ _ _ _) vt (live_perm _ _ _)
  refine ⟨C,⟨vc.1,fun rs r _ => vc.2 rs r (Or.inl trivial)⟩,?_⟩
  intro rs P β opt cap free
  obtain ⟨x,y,p⟩ := free.1
  have eq : serves (I:=Bool) = hit2S E .L .H2 := by
    funext r s
    apply propext
    constructor
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl ⟨h,trivial⟩
      · exact Or.inr ⟨h,trivial⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  rw [eq] at p
  rw [mul_assoc]
  apply pay
  exact light_choice D v u E O B hv hu bp .H2 (near_radius D v u E O B hv hu bp close)
    (pq rs P opt cap) (pa rs P opt cap) pt p

private def Route (E : X → Label → Prop) (rs : List X) (β : ℝ) (a b : Label) :=
  ∃ x y, Phase.Path (pairDist D 1 v u a b) x (rs.map (hit2S E a b)) y β

private theorem orient (E : X → Label → Prop) (rs : List X) (β : ℝ)
    (free : sideCost D 1 v u E rs β) :
    Route D v u E rs β .L .H2 ∨ Route D v u E rs β .L .H3 ∨
      Route D v u E rs β .H2 .H3 := by
  obtain ⟨a,b,ab,⟨x,y,p⟩,_⟩ := free.1
  cases a <;> cases b
  · exact (ab rfl).elim
  · exact Or.inl ⟨_,_,p⟩
  · exact Or.inr (Or.inl ⟨_,_,p⟩)
  · exact Or.inl ⟨_,_,exchange p⟩
  · exact (ab rfl).elim
  · exact Or.inr (Or.inr ⟨_,_,p⟩)
  · exact Or.inr (Or.inl ⟨_,_,exchange p⟩)
  · exact Or.inr (Or.inr ⟨_,_,exchange p⟩)
  · exact (ab rfl).elim

theorem side_budget (hv : 1 ≤ v) (hu : v ≤ u)
    (candidates : AnchorBound D v u) (E : X → Label → Prop) (light : ∀ x, E x .L)
    (dis : ∀ x, ¬(E x .H2 ∧ E x .H3)) : SideBudget D v u E := by
  intro O B bp
  obtain ⟨A,va,pa⟩ := candidates E O B light bp
  obtain ⟨Q,vq,pq⟩ := splitCandidate D v u E O B hv hu light
  obtain ⟨T,vt,pt⟩ := pairCandidate D v u E O hv hu .L .H2 (by decide)
  obtain ⟨U,vu,pu⟩ := pairCandidate D v u E O hv hu .L .H3 (by decide)
  obtain ⟨W,vw,pw⟩ := pairCandidate D v u E O hv hu .H2 .H3 (by decide)
  obtain ⟨C,vc,pay⟩ := combineFive (three_laws D 1 v u zero_le_one
    (zero_le_one.trans hv) (zero_le_one.trans (hv.trans hu))) va (fun _ _ _ => trivial)
    vq (splitLive_perm _ _ _ _) vt (live_perm _ _ _) vu (live_perm _ _ _) vw (live_perm _ _ _)
  refine ⟨C,⟨vc.1,fun rs r _ => vc.2 rs r (Or.inl trivial)⟩,?_⟩
  intro rs P β opt cap free
  rw [mul_assoc]
  apply pay
  have q := pq rs P opt cap
  have a := pa rs P opt cap
  rcases orient D v u E rs β free with ⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩
  · rcases light_choice D v u E O B hv hu bp .H2 (side_radius D v u E O B hv hu dis _ (by decide))
      q a pt p with z|z|z
    · exact .inl z
    · exact .inr (.inl z)
    · exact .inr (.inr (.inl z))
  · rcases light_choice D v u E O B hv hu bp .H3 (side_radius D v u E O B hv hu dis _ (by decide))
      q a pu p with z|z|z
    · exact .inl z
    · exact .inr (.inl z)
    · exact .inr (.inr (.inr (.inl z)))
  · have m := pair_laws D 1 v u zero_le_one hv hu .H2 .H3
    have bn := (m.nn _ _).trans (p.direct m)
    right; right
    rcases cases_heavy D v u E O rs hv hu (fun r h k => dis r ⟨h,k⟩) opt cap p with z|z|z
    · right; right
      exact below D v u E O B hv hu pw z (by linarith only [bn,bp])
    · left
      exact below D v u E O B hv hu pt z (by linarith only [bn,bp])
    · right; left
      exact below D v u E O B hv hu pu z (by linarith only [bn,bp])

end PairBridge
