import Chains
import Cover

/-!
Connect the switch lemma to the width-two theorem, including the
conflict-free triple case. Nat is the time index, *not* the distance
in 'assignment'. The corollary 'paths' bounds actual list sums using
a cumulative movement clock in nonnegative integer units.
-/
namespace ServerOuter
open ServerChains ServerCover

variable {H L : Rel} {S : List Nat}
def endpoint (L : Rel) (S : List Nat) (x : Nat) : Prop :=
  ∃ u ∈ S, ¬ Comp L x u

def forbidden (H L : Rel) (S : List Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬Comp L x y → ¬Comp H x z → ¬Comp H y z →
    endpoint L S z → False

/-- Use a conflict partner u of the middle time. If it is outside
the interval then the outermost light link also cannot be cheap. -/
private theorem ordered (h : Chron H) (l : Chron L)
    (cheaper : ∀ x y, H x y → L x y)
    (avoid : forbidden H L S)
    {x z y : Nat} (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S)
    (ex : endpoint L S x) (ez : endpoint L S z) (ey : endpoint L S y)
    (xz : x ≤ z) (zy : z ≤ y)
    (nxz : ¬Comp H x z) (nzy : ¬Comp H z y) (nxy : ¬Comp H x y) : False := by
  obtain ⟨u,hu,uz⟩ := ez
  have xu : Comp H x u := Classical.byContradiction fun no =>
    avoid z hz u hu x hx uz (fun a => nxz (flip a))
      (fun a => no (flip a)) ex
  have uy : Comp H u y := Classical.byContradiction fun no =>
    avoid z hz u hu y hy uz nzy no ey
  by_cases a : u ≤ x
  · have p := cheaper _ _ (orient h a (flip xu))
    have q : Comp L x z := Classical.byContradiction fun no =>
      avoid x hx z hz y hy no nxy nzy ey
    exact uz (Or.inr (l.trans p (orient l xz q)))
  by_cases b : y ≤ u
  · have p := cheaper _ _ (orient h b (flip uy))
    have q : Comp L z y := Classical.byContradiction fun no =>
      avoid z hz y hy x hx no (fun c => nxz (flip c)) (fun c => nxy (flip c)) ex
    exact uz (Or.inl (l.trans (orient l zy q) p))
  exact nxy (Or.inl (h.trans (orient h (by omega) xu) (orient h (by omega) uy)))

theorem chains (h : Chron H) (l : Chron L) (cheaper : ∀ x y, H x y → L x y)
    (avoid : forbidden H L S) :
    ∃ c : Nat → Bool, (∀ x ∈ S, ∀ y ∈ S, c x = true → c y = true → Comp H x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = false → c y = false → Comp L x y) := by
  classical
  let E := S.filter (fun x => decide (endpoint L S x))
  have mem : ∀ x, x ∈ E ↔ x ∈ S ∧ endpoint L S x := by intro x; simp [E]
  have narrow : Narrow H E := by
    intro x hx y hy z hz xy
    obtain ⟨hx',ex⟩ := (mem _).mp hx
    obtain ⟨hy',ey⟩ := (mem _).mp hy
    obtain ⟨hz',ez⟩ := (mem _).mp hz
    apply Classical.byContradiction
    intro bad
    have xz : ¬Comp H x z := fun a => bad (Or.inl a)
    have yz : ¬Comp H y z := fun a => bad (Or.inr a)
    have yx : ¬Comp H y x := fun a => xy (flip a)
    have zx : ¬Comp H z x := fun a => xz (flip a)
    have zy : ¬Comp H z y := fun a => yz (flip a)
    have A := @ordered H L S h l cheaper avoid
    by_cases p : x ≤ y
    · by_cases q : y ≤ z
      · exact @A x y z hx' hy' hz' ex ey ez p q xy yz xz
      by_cases r : x ≤ z
      · exact @A x z y hx' hz' hy' ex ez ey r (by omega) xz zy xy
      · exact @A z x y hz' hx' hy' ez ex ey (by omega) p zx xy zy
    · by_cases q : x ≤ z
      · exact @A y x z hy' hx' hz' ey ex ez (by omega) q yx xz yz
      by_cases r : y ≤ z
      · exact @A y z x hy' hz' hx' ey ez ex r (by omega) yz zx yx
      · exact @A z y x hz' hy' hx' ez ey ex (by omega) (by omega) zy yx zx
  obtain ⟨f,hf⟩ := split_two h E narrow
  refine ⟨fun x => if x ∈ E then f x else false, ?_, ?_⟩
  · intro x _ y _ a b
    dsimp only at a b
    split at a <;> split at b <;> try contradiction
    exact hf x (by assumption) y (by assumption) (a.trans b.symm)
  · intro x hx y hy a b
    apply Classical.byContradiction
    intro n
    have e₁ := (mem x).mpr ⟨hx,y,hy,n⟩
    have e₂ := (mem y).mpr ⟨hy,x,hx,fun a => n (flip a)⟩
    simp only [e₁,e₂,if_true] at a b
    rcases hf x e₁ y e₂ (a.trans b.symm) with e|e
    · exact n (Or.inl (cheaper _ _ e))
    · exact n (Or.inr (cheaper _ _ e))

variable {I : Type} {ids : List I} {f : I → Nat → Label}

def Nine (ids : List I) (f : I → Nat → Label) :=
  ∃ (g : List I) (c : Label), g.Sublist ids ∧ g.length = 9 ∧
    c ≠ Label.L ∧ ∀ t, g.countP (atLabel f t c) ≤ 1

/-- Abstract dichotomy. Noncheap pairs are required to force a
label change (for H, only equality of heavy labels is excluded). -/
theorem assignment (nd : ids.Nodup) (sep : Separated ids f)
    (n : 21 ≤ ids.length) (h : Chron H) (l : Chron L)
    (cheaper : ∀ x y, H x y → L x y)
    (light : ∀ x ∈ S, ∀ y ∈ S, ¬Comp L x y → Conflict ids f x y)
    (heavy : ∀ x ∈ S, ∀ y ∈ S, ¬Comp H x y → NoSharedHeavy ids f x y) :
    Nine ids f ∨
    ∃ c : Nat → Bool, (∀ x ∈ S, ∀ y ∈ S, c x = true → c y = true → Comp H x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = false → c y = false → Comp L x y) := by
  rcases outer_cover nd sep n with e|e
  · exact Or.inl e
  right
  apply chains h l cheaper
  intro x hx y hy z hz xy xz yz ez
  obtain ⟨u,hu,zu⟩ := ez
  exact e x y z u (light x hx y hy xy) (heavy x hx z hz xz)
    (heavy y hy z hz yz) (light z hz u hu zu)

end ServerOuter
