import BasicServer
import Mathlib.Data.Fintype.Perm

/-!
Weight-preserving permutations act isometrically on tuples. We use
the induced pseudometric on labelled tuples, so two representatives
of one orbit have distance zero. Phase.DistLaws and the phase
transformation require only the pseudometric axioms. All output
trajectories can be lifted back to actual labelled tuples online.
-/

noncomputable section
namespace Online
variable {I X : Type} [Fintype I]

theorem weighted_regular_ok [Nonempty I] {w : I → ℝ} {D : X → X → ℝ} (d : Phase.DistLaws D)
    (pos : ∀ i, 0 ≤ w i) (ok : List X → Prop) : Regular (weighted w D) serves ok :=
  regular_of_gated (weighted_laws d pos) fun _ _ r _ => weighted_gate d pos r

abbrev Relab (w : I → ℝ) := {π : Equiv.Perm I // ∀ i, w (π i) = w i}

namespace Relab
variable {w : I → ℝ}

def id (w : I → ℝ) : Relab w := ⟨Equiv.refl I,fun _ => rfl⟩
def comp (π ρ : Relab w) : Relab w :=
  ⟨ρ.val.trans π.val,fun i => (π.property (ρ.val i)).trans (ρ.property i)⟩
def inv (π : Relab w) : Relab w :=
  ⟨π.val.symm,fun i => by
    have e := π.property (π.val.symm i)
    rw [Equiv.apply_symm_apply] at e
    exact e.symm⟩

theorem iso (D : X → X → ℝ) (π : Relab w) (x y : I → X) :
    weighted w D (x ∘ π.val) (y ∘ π.val) = weighted w D x y := by
  unfold weighted
  refine Eq.trans ?_ (Equiv.sum_comp π.val (fun i => w i * D (x i) (y i)))
  apply Finset.sum_congr rfl
  intro i _
  rw [π.property]; rfl

end Relab

private theorem perm_min (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) :
    ∃ π : Relab w, ∀ ρ : Relab w,
      weighted w D x (y ∘ π.val) ≤ weighted w D x (y ∘ ρ.val) := by
  classical
  let l := (Finset.univ : Finset (Relab w)).toList
  have mem (π : Relab w) : π ∈ l := by simp [l]
  obtain ⟨π,_,best⟩ := Phase.gated_min_list le_total l
    (List.ne_nil_of_mem (mem (Relab.id w))) (fun π => weighted w D x (y ∘ π.val))
  exact ⟨π,fun ρ => best ρ (mem ρ)⟩

def orbit (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) : ℝ :=
  weighted w D x (y ∘ (perm_min w D x y).choose.val)

theorem orbit_le_perm (w : I → ℝ) (D : X → X → ℝ) (x y : I → X)
    (π : Equiv.Perm I) (hπ : ∀ i, w (π i) = w i) :
    orbit w D x y ≤ weighted w D x (y ∘ π) :=
  (perm_min w D x y).choose_spec ⟨π,hπ⟩

theorem orbit_le (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) :
    orbit w D x y ≤ weighted w D x y :=
  (perm_min w D x y).choose_spec (Relab.id w)

theorem orbit_attained (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) :
    ∃ π : Relab w, orbit w D x y = weighted w D x (y ∘ π.val) :=
  ⟨(perm_min w D x y).choose,rfl⟩

theorem orbit_edge (w : I → ℝ) (D : X → X → ℝ) (x y : I → X) (π : Relab w) :
    ∃ ρ : Relab w, orbit w D x y = weighted w D (x ∘ π.val) (y ∘ ρ.val) := by
  obtain ⟨ρ,pay⟩ := orbit_attained w D x y
  exact ⟨ρ.comp π, pay.trans (π.iso D x (y ∘ ρ.val)).symm⟩

variable {w : I → ℝ} {D : X → X → ℝ}

theorem orbit_laws (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) :
    Phase.DistLaws (orbit w D) := by
  have m := weighted_laws d pos
  have back (x y : I → X) : orbit w D y x ≤ orbit w D x y := by
    obtain ⟨π,h⟩ := orbit_attained w D x y
    rw [h, m.sym, ← (π.inv.iso D (y ∘ π.val) x)]
    have e : (y ∘ π.val) ∘ π.inv.val = y := by
      funext i
      exact congrArg y (π.val.apply_symm_apply i)
    rw [e]
    exact orbit_le_perm w D _ _ _ π.inv.property
  refine ⟨fun _ _ => m.nn _ _, fun x => ?_, fun x y => le_antisymm (back y x) (back x y), ?_⟩
  · exact le_antisymm ((orbit_le w D x x).trans_eq (m.zero _)) (m.nn _ _)
  · intro x y z
    obtain ⟨π,xy⟩ := orbit_attained w D x y
    obtain ⟨ρ,yz⟩ := orbit_edge w D y z π
    rw [xy,yz]
    exact (orbit_le_perm w D _ _ _ ρ.property).trans (m.tri _ _ _)

theorem orbitGate [Nonempty I] (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) (r : X) :
    Phase.Gated (orbit w D) (serves r) := by
  intro x
  obtain ⟨l,ne,valid,g⟩ := weighted_gate d pos r x
  refine ⟨l,ne,valid,?_⟩
  rintro z ⟨i,hi⟩
  obtain ⟨π,pay⟩ := orbit_attained w D x z
  have hit : serves r (z ∘ π.val) :=
    ⟨π.val.symm i,by simp [hi]⟩
  obtain ⟨y,hy,h⟩ := g _ hit
  exact ⟨y,hy,(add_le_add (orbit_le w D x y)
    (orbit_le_perm w D y z _ π.property)).trans (h.trans_eq pay.symm)⟩

theorem orbit_regular [Nonempty I] (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (ok : List X → Prop) : Regular (orbit w D) serves ok :=
  regular_of_gated (orbit_laws d pos) fun _ _ r _ => orbitGate d pos r


private theorem lift_aux {x y : I → X} {t : ℝ} {qs : List ((I → X) → Prop)}
    (h : Phase.Path (orbit w D) x qs y t)
    (hs : ∀ r ∈ qs, ∀ z (π : Relab w), r z → r (z ∘ π.val)) (π : Relab w) :
    ∃ ρ : Relab w, Phase.Path (weighted w D) (x ∘ π.val) qs (y ∘ ρ.val) t := by
  induction h generalizing π with
  | idle _ => exact ⟨π,.idle _⟩
  | @move x z _ _ _ _ ih =>
    obtain ⟨π',eq⟩ := orbit_edge w D x z π
    obtain ⟨ρ,hρ⟩ := ih hs π'
    rw [eq]
    exact ⟨ρ,.move hρ⟩
  | hit hr _ ih =>
    obtain ⟨ρ,hρ⟩ := ih (fun r hm => hs r (List.mem_cons_of_mem _ hm)) π
    exact ⟨ρ,.hit (hs _ (List.mem_cons_self ..) _ π hr) hρ⟩

variable {rs : List X} {x y O : I → X} {t P : ℝ}

theorem orbit_lift_path (h : Phase.Path (orbit w D) x (rs.map serves) y t) :
    ∃ π : Relab w, Phase.Path (weighted w D) x (rs.map serves) (y ∘ π.val) t := by
  refine lift_aux h ?_ (Relab.id w)
  intro r hr z π hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi⟩ := hz
  exact ⟨π.val.symm i,by simp [hi]⟩

theorem orbit_project_path {qs : List ((I → X) → Prop)} (h : Phase.Path (weighted w D) x qs y t) :
    ∃ u, Phase.Path (orbit w D) x qs y u ∧ u ≤ t := by
  induction h with
  | idle x => exact ⟨0,.idle x,le_rfl⟩
  | move _ ih =>
    obtain ⟨u,hu,pay⟩ := ih
    exact ⟨_,.move hu, add_le_add (orbit_le w D _ _) pay⟩
  | hit hr _ ih =>
    obtain ⟨u,hu,pay⟩ := ih
    exact ⟨u,.hit hr hu,pay⟩

theorem orbit_opt_iff :
    Phase.Opt (orbit w D) O (rs.map serves) P ↔ Phase.Opt (weighted w D) O (rs.map serves) P := by
  constructor
  · rintro ⟨⟨z,hz⟩,best⟩
    obtain ⟨π,p⟩ := orbit_lift_path hz
    refine ⟨⟨_,p⟩,?_⟩
    intro y u p
    obtain ⟨v,hv,pay⟩ := orbit_project_path p
    exact (best _ _ hv).trans pay
  · rintro ⟨⟨z,hz⟩,best⟩
    have low : ∀ y u, Phase.Path (orbit w D) O (rs.map serves) y u → P ≤ u := by
      intro y u p
      obtain ⟨π,hπ⟩ := orbit_lift_path p
      exact best _ _ hπ
    obtain ⟨u,p,le⟩ := orbit_project_path hz
    exact ⟨⟨z,(le_antisymm le (low z _ p)) ▸ p⟩, low⟩

theorem orbit_free_iff (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) {f : (I → X) → ℝ} :
    Phase.FreeWork (orbit w D) (rs.map serves) f ↔ Phase.FreeWork (weighted w D) (rs.map serves) f := by
  have lift (a b : I → X) (t : ℝ) (h : Phase.Path (orbit w D) a (rs.map serves) b t) :
      ∃ c, Phase.Path (weighted w D) c (rs.map serves) b t := by
    have rev := h.reversed (orbit_laws d pos)
    rw [← List.map_reverse] at rev
    obtain ⟨π,hπ⟩ := orbit_lift_path rev
    have rev' := hπ.reversed (weighted_laws d pos)
    rw [← List.map_reverse,List.reverse_reverse] at rev'
    exact ⟨_,rev'⟩
  constructor
  · intro h b
    obtain ⟨⟨a,path⟩,best⟩ := h b
    refine ⟨lift _ _ _ path,?_⟩
    intro y u p
    obtain ⟨v,hv,pay⟩ := orbit_project_path p
    exact (best _ _ hv).trans pay
  · intro h b
    obtain ⟨⟨a,path⟩,best⟩ := h b
    have low : ∀ y u, Phase.Path (orbit w D) y (rs.map serves) b u → f b ≤ u := by
      intro y u p
      obtain ⟨c,hc⟩ := lift _ _ _ p
      exact best _ _ hc
    obtain ⟨u,p,le⟩ := orbit_project_path path
    exact ⟨⟨a,(le_antisymm le (low a _ p)) ▸ p⟩, low⟩

theorem orbit_work (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i) {f g : (I → X) → ℝ}
    (hf : Phase.Work (orbit w D) O (rs.map serves) f)
    (hg : Phase.Work (weighted w D) O (rs.map serves) g) (y : I → X) :
    (∃ π : Relab w, f y = g (y ∘ π.val)) ∧ ∀ π : Relab w, f y ≤ g (y ∘ π.val) := by
  have low (π : Relab w) : f y ≤ g (y ∘ π.val) := by
    have zero : orbit w D (y ∘ π.val) y = 0 :=
      le_antisymm ((orbit_le_perm w D _ _ _ π.property).trans_eq ((weighted_laws d pos).zero _))
        ((orbit_laws d pos).nn _ _)
    obtain ⟨u,p,le⟩ := orbit_project_path (hg (y ∘ π.val)).1
    have step : Phase.Path (orbit w D) (y ∘ π.val) [] y (orbit w D (y ∘ π.val) y + 0) :=
      .move (.idle _)
    have h := p.join step
    rw [List.append_nil,zero,add_zero,add_zero] at h
    exact ((hf y).2 _ h).trans le
  obtain ⟨π,h⟩ := orbit_lift_path (hf y).1
  exact ⟨⟨π, le_antisymm (low π) ((hg _).2 _ h)⟩,low⟩

theorem orbit_project_cost (w : I → ℝ) (D : X → X → ℝ) (A : Strategy X (I → X)) (rs : List X) :
    cost (orbit w D) A rs ≤ cost (weighted w D) A rs := by
  induction rs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton rs r ih =>
    rw [cost_snoc,cost_snoc]
    exact add_le_add ih (orbit_le _ _ _ _)

theorem orbit_lift_strategy (w : I → ℝ) (D : X → X → ℝ) {ok : List X → Prop}
    (closed : Closed ok) {A : Strategy X (I → X)} (valid : Valid serves ok O A) :
    ∃ B, Valid serves ok O B ∧
    ∀ rs, ok rs → (∃ π : Relab w, B rs = A rs ∘ π.val) ∧
      cost (weighted w D) B rs = cost (orbit w D) A rs := by
  let J (rs : List X) (x : I → X) (p : ℝ) :=
    (∃ π : Relab w, x = A rs ∘ π.val) ∧ p = cost (orbit w D) A rs
  refine followInvariant (d:=weighted w D) closed O J ⟨⟨Relab.id w,valid.1.symm⟩,rfl⟩ ?_
  rintro rs r x t good ⟨⟨π,rfl⟩,rfl⟩
  obtain ⟨ρ,eq⟩ := orbit_edge w D (A rs) (A (rs++[r])) π
  obtain ⟨i,hi⟩ := valid.2 rs r good
  exact ⟨_,⟨ρ.val.symm i,by simp [hi]⟩,⟨ρ,rfl⟩,by rw [cost_snoc,eq]⟩

theorem orbit_competitive {ok : List X → Prop} {C : ℝ} (closed : Closed ok)
    (H : Competitive (orbit w D) serves ok C) :
    Competitive (weighted w D) serves ok C := by
  intro O
  obtain ⟨A,va,bound⟩ := H O
  obtain ⟨B,vb,pay⟩ := orbit_lift_strategy w D closed va
  refine ⟨B,vb,?_⟩
  intro seq ok' t ht
  rw [(pay seq ok').2]
  exact bound seq ok' t (orbit_opt_iff.mpr ht)

end Online
