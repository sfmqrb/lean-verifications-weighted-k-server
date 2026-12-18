import LexCompetitive

/-! Moving between ordinary tuple notation and the finite dependent tuples
used for the lexicographic transformation. Both distances and service are
preserved exactly. -/
noncomputable section
namespace Online.LexJump
open Phase
variable {S R T I : Type} {X : I → Type} [Fintype I]
  {D : S → S → ℝ} {hit : R → S → Prop} {d : Space X} {U : R → Names X}
  {rs : List R} {ok : List R → Prop} {c : ℝ}

structure Encoding (D : S → S → ℝ) (hit : R → S → Prop) (d : Space X) (U : R → Names X) where
  encode : S ≃ State X
  dist : ∀ a b, productDist d (encode a) (encode b) = D a b
  serve : ∀ r x, serves U r (encode x) ↔ hit r x

theorem convertPath {F : T → T → ℝ} {serve : R → T → Prop}
    (f : S → T) (hd : ∀ a b, F (f a) (f b) = D a b)
    (hs : ∀ r x, serve r (f x) ↔ hit r x)
    {a b t} (p : Path D a (rs.map hit) b t) : Path F (f a) (rs.map serve) (f b) t := by
  generalize eq : rs.map hit = vs at p
  induction p generalizing rs with
  | idle a =>
    cases rs with
    | nil => exact .idle _
    | cons => simp at eq
  | @move x y _ _ _ _ ih =>
    rw [←hd x y]
    exact .move (ih eq)
  | @hit a _ _ _ _ h _ ih =>
    cases rs with
    | nil => simp at eq
    | cons r rs =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq.symm
      exact .hit ((hs r a).mpr h) (ih eq'.symm)

namespace Encoding
variable (E : Encoding D hit d U)
theorem dist_back (a b : State X) :
    D (E.encode.symm a) (E.encode.symm b) = productDist d a b := by
  rw [←E.dist,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem serve_back (r : R) (x : State X) :
    hit r (E.encode.symm x) ↔ serves U r x := by
  rw [←E.serve,Equiv.apply_symm_apply]

def lift (A : S → Strategy R S) (x : State X) : Strategy R (State X) :=
  E.encode ∘ A (E.encode.symm x)

theorem cost_eq (A : Strategy R S) (rs : List R) :
    cost (productDist d) (E.encode ∘ A) rs = cost D A rs := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [cost_snoc,cost_snoc,ih,Function.comp_apply,Function.comp_apply,E.dist]

theorem copy_lift {m : ℕ} {a : Scale ℝ} {A : S → Strategy R S}
    (copy : Restart.Copy D hit ok a m A) :
    Restart.Copy (productDist d) (serves U) ok a m (E.lift A) := by
  intro x
  obtain ⟨valid,bound⟩ := copy (E.encode.symm x)
  refine ⟨⟨?_,fun u r h => (E.serve _ _).mpr (valid.2 u r h)⟩,?_⟩
  · simp only [lift,Function.comp_apply,valid.1,Equiv.apply_symm_apply]
  intro rs h P w opt free v ind
  have opt' : Opt D (E.encode.symm x) (rs.map hit) P := by
    obtain ⟨z,path⟩ := opt.1
    refine ⟨⟨_,convertPath _ E.dist_back E.serve_back path⟩,?_⟩
    intro y t p
    have q := convertPath _ E.dist E.serve p
    rw [Equiv.apply_symm_apply] at q
    exact opt.2 _ _ q
  have free' : FreeWork D (rs.map hit) (w ∘ E.encode) := by
    intro z
    obtain ⟨y,path⟩ := (free (E.encode z)).1
    have q := convertPath _ E.dist_back E.serve_back path
    rw [Equiv.symm_apply_apply] at q
    exact ⟨⟨_,q⟩,fun _ _ p => (free (E.encode z)).2 _ _ (convertPath _ E.dist E.serve p)⟩
  have ind' : Independent D (w ∘ E.encode) (E.encode.symm ∘ v) m := by
    intro i j hi hj ne
    simp only [Function.comp_apply,Equiv.apply_symm_apply,E.dist_back]
    exact ind i j hi hj ne
  have b := bound rs h _ _ opt' free' _ ind'
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at b
  rw [lift,E.cost_eq]
  exact b

variable [LinearOrder I]

def replay (c : ℝ) (hc : 1 ≤ c) (A : S → Strategy R S) (O : S) : Strategy R S :=
  E.encode.symm ∘ transformed U d c hc (E.lift A) (E.encode O)

theorem competitive (m : ∀ i, DistLaws (d i)) (sep : ∀ x y, D x y = 0 → x = y)
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ U r i)
    (hc : 1 ≤ c) {A : S → Strategy R S}
    (copy : Restart.Copy D hit ok (factor c hc) 3 A) (O : S) :
    Valid hit ok O (E.replay c hc A O) ∧
    ∀ rs, ok rs → ∀ t, Opt D O (rs.map hit) t →
      cost D (E.replay c hc A O) rs ≤ RSS c 3 * t := by
  have sep' (x y) (h : productDist d x y = 0) := E.encode.symm.injective
    (sep _ _ ((E.dist_back x y).trans h))
  obtain ⟨v,b⟩ := m3 m sep' closed named hc (E.copy_lift copy) (E.encode O)
  refine ⟨⟨?_,fun u r h => (E.serve_back _ _).mpr (v.2 u r h)⟩,?_⟩
  · simp only [replay,Function.comp_apply,v.1,Equiv.symm_apply_apply]
  intro rs valid t opt
  obtain ⟨z,p⟩ := opt.1
  have opt' : Opt (productDist d) (E.encode O) (rs.map (serves U)) t := by
    refine ⟨⟨_,convertPath _ E.dist E.serve p⟩,?_⟩
    intro y s q
    have path := convertPath _ E.dist_back E.serve_back q
    rw [Equiv.symm_apply_apply] at path
    exact opt.2 _ _ path
  rw [←E.cost_eq]
  simpa only [replay,Function.comp_def,Equiv.apply_symm_apply] using b rs valid t opt'

end Encoding
end Online.LexJump
