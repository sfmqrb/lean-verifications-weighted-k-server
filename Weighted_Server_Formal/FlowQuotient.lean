import FlowGroup
import Reduction

/-! Lemma 3.1 and its competitive transformation, for any subgroup of
weight-preserving permutations. A permutation word is encoded by the coset
of the map that sends each label to its position in the word. -/
noncomputable section
namespace FlowGroup
open Online
variable {I X : Type} [Fintype I] (G : Subgroup (Equiv.Perm I))

section Keys
variable [DecidableEq I]
private def labels (I : Type) [Fintype I] := (Finset.univ : Finset I).toList

private theorem encode (p : List I) (hp : p.Perm (labels I)) :
    ∃ g : Equiv.Perm I, ∀ i, (labels I).idxOf (g i) = p.idxOf i := by
  have mem (i : I) : i ∈ p := hp.mem_iff.mpr (by simp [labels])
  have bound (i : I) : p.idxOf i < (labels I).length :=
    (List.idxOf_lt_length (mem i)).trans_eq hp.length_eq
  let f := fun i => (labels I)[p.idxOf i]'(bound i)
  have nd : (labels I).Nodup := Finset.nodup_toList _
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro i j eq
    exact (List.idxOf_inj (mem i) (mem j)).mp (nd.getElem_inj_iff.mp eq)
  exact ⟨Equiv.ofBijective f bij,fun i => List.idxOf_getElem nd _ (bound i)⟩

private def order (p : List I) : Equiv.Perm I := by
  classical
  exact if hp : p.Perm (labels I) then (encode p hp).choose else 1

private theorem position (p : List I) (hp : p.Perm (labels I)) (i : I) :
    (labels I).idxOf ((order p) i) = p.idxOf i := by
  unfold order
  rw [dif_pos hp]
  exact (encode p hp).choose_spec i

private def key (p : List I) : Equiv.Perm I ⧸ G := QuotientGroup.mk (order p)

private theorem align (ts : List Nat) (a b : Nat → I)
    (ha : (ts.map a).Perm (labels I)) (hb : (ts.map b).Perm (labels I))
    (same : key G (ts.map a) = key G (ts.map b)) :
    ∃ π : Equiv.Perm I, π ∈ G ∧ ∀ t ∈ ts, π (a t) = b t := by
  have na : (ts.map a).Nodup := ha.nodup_iff.mpr (Finset.nodup_toList _)
  have nb : (ts.map b).Nodup := hb.nodup_iff.mpr (Finset.nodup_toList _)
  have mem (i : I) : i ∈ labels I := by simp [labels]
  refine ⟨(order (ts.map b))⁻¹ * order (ts.map a),QuotientGroup.eq.mp same.symm,?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
  have eq : order (ts.map a) (a ts[j]) = order (ts.map b) (b ts[j]) := by
    rw [←List.idxOf_inj (mem _) (mem _),position _ ha,position _ hb]
    have ea := List.idxOf_getElem na j (by simpa)
    have eb := List.idxOf_getElem nb j (by simpa)
    rw [List.getElem_map] at ea eb
    exact ea.trans eb.symm
  rw [Equiv.Perm.mul_apply,eq,Equiv.Perm.inv_apply_self]
end Keys

def amount : Nat := (Fintype.card I).factorial / Nat.card G + 1

theorem two : 2 ≤ amount G := by
  classical
  have pos : 0 < Nat.card (Equiv.Perm I ⧸ G) := Nat.card_pos
  rw [count] at pos
  unfold amount
  omega

theorem bound (D : X → X → ℝ) (d : Phase.DistLaws D) (w : I → ℝ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (rs : List X)
    (start last : Nat → I → X) (bill : Nat → ℝ)
    (paths : ∀ j < amount G,
      Phase.Path (weighted w D) (start j) (rs.map serves) (last j) (bill j))
    (P : ℝ) (free : FL D (Fintype.card I - 1) rs P)
    (twoI : 2 ≤ Fintype.card I) (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    (sep : ∀ j < amount G, ∀ l < amount G, j < l →
      bill j + bill l < dist G w D (last j) (last l)) :
    w₀ * P ≤ Phase.sum bill (amount G) := by
  classical
  letI := Fintype.ofFinite (Equiv.Perm I ⧸ G)
  let keys := (Finset.univ : Finset (Equiv.Perm I ⧸ G)).toList
  have many : keys.length < amount G := by
    unfold keys amount
    rw [Finset.length_toList,Finset.card_univ,←Nat.card_eq_fintype_card,count]
    exact Nat.lt_succ_self _
  refine FlowCost.splice D d w w₀ hw₀ low rs _ start last bill paths P free twoI
    (key G) keys (fun _ _ => by simp [keys]) (two G) many ?_
  intro j hj l hl jl ts _ a b pa pb same
  obtain ⟨π,hπ,matchLabels⟩ := align G ts a b pa pb same
  exact ⟨π,pres π hπ,matchLabels,(sep j hj l hl jl).trans_le (le_perm G w D _ _ _ hπ)⟩

variable {w : I → ℝ} {D : X → X → ℝ} {x y O : I → X} {rs : List X} {t P : ℝ}

private theorem lift_aux (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {qs : List ((I → X) → Prop)} (p : Phase.Path (dist G w D) x qs y t)
    (named : ∀ r ∈ qs, ∃ a, r = serves a)
    (π : Equiv.Perm I) (hp : π ∈ G) :
    ∃ ρ : Equiv.Perm I, ρ ∈ G ∧ Phase.Path (weighted w D) (x ∘ π) qs (y ∘ ρ) t := by
  induction p generalizing π with
  | idle => exact ⟨π,hp,.idle _⟩
  | @move x z y _ _ _ ih =>
    obtain ⟨σ,hσ,eq⟩ := edge G w D x z pres π hp
    obtain ⟨ρ,hρ,path⟩ := ih named σ hσ
    rw [eq]
    exact ⟨ρ,hρ,.move path⟩
  | @hit x z qs r t hit tail ih =>
    obtain ⟨a,rfl⟩ := named r (by simp)
    obtain ⟨i,hi⟩ := hit
    obtain ⟨ρ,hρ,path⟩ := ih (fun f hf => named f (List.mem_cons_of_mem _ hf)) π hp
    exact ⟨ρ,hρ,.hit ⟨π.symm i,by simp [hi]⟩ path⟩

theorem lift_path (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    (p : Phase.Path (dist G w D) x (rs.map serves) y t) :
    ∃ ρ : Equiv.Perm I, ρ ∈ G ∧ Phase.Path (weighted w D) x (rs.map serves) (y ∘ ρ) t := by
  refine lift_aux G pres p ?_ 1 G.one_mem
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨a,rfl⟩

theorem project_path {qs : List ((I → X) → Prop)} (p : Phase.Path (weighted w D) x qs y t) :
    ∃ u, Phase.Path (dist G w D) x qs y u ∧ u ≤ t := by
  induction p with
  | idle => exact ⟨0,.idle _,le_rfl⟩
  | move _ ih =>
    obtain ⟨u,path,low⟩ := ih
    exact ⟨_,.move path,add_le_add (le G w D _ _) low⟩
  | hit hit _ ih =>
    obtain ⟨u,path,low⟩ := ih
    exact ⟨u,.hit hit path,low⟩

theorem opt_iff (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) :
    Phase.Opt (dist G w D) O (rs.map serves) P ↔ Phase.Opt (weighted w D) O (rs.map serves) P := by
  constructor
  · rintro ⟨⟨z,p⟩,best⟩
    obtain ⟨π,_,path⟩ := lift_path G pres p
    refine ⟨⟨_,path⟩,?_⟩
    intro y u q
    obtain ⟨v,path',low⟩ := project_path G q
    exact (best _ _ path').trans low
  · rintro ⟨⟨z,p⟩,best⟩
    have low : ∀ y u, Phase.Path (dist G w D) O (rs.map serves) y u → P ≤ u := by
      intro y u q
      obtain ⟨π,_,path⟩ := lift_path G pres q
      exact best _ _ path
    obtain ⟨v,path',pay⟩ := project_path G p
    exact ⟨⟨z,(le_antisymm pay (low _ _ path')) ▸ path'⟩,low⟩

theorem free_iff (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) {f : (I → X) → ℝ} :
    Phase.FreeWork (dist G w D) (rs.map serves) f ↔ Phase.FreeWork (weighted w D) (rs.map serves) f := by
  have backwards (a b : I → X) (c : ℝ) (p : Phase.Path (dist G w D) a (rs.map serves) b c) :
      ∃ x, Phase.Path (weighted w D) x (rs.map serves) b c := by
    have rev := p.reversed (laws G d pos pres)
    rw [←List.map_reverse] at rev
    obtain ⟨π,_,path⟩ := lift_path G pres rev
    have orig := path.reversed (weighted_laws d pos)
    rw [←List.map_reverse,List.reverse_reverse] at orig
    exact ⟨_,orig⟩
  constructor
  · intro h b
    obtain ⟨⟨a,p⟩,best⟩ := h b
    refine ⟨backwards _ _ _ p,?_⟩
    intro y c q
    obtain ⟨v,path,low⟩ := project_path G q
    exact (best _ _ path).trans low
  · intro h b
    obtain ⟨⟨a,p⟩,best⟩ := h b
    have low : ∀ y c, Phase.Path (dist G w D) y (rs.map serves) b c → f b ≤ c := by
      intro y c q
      obtain ⟨x,hx⟩ := backwards _ _ _ q
      exact best _ _ hx
    obtain ⟨v,path,pay⟩ := project_path G p
    exact ⟨⟨a,(le_antisymm pay (low _ _ path)) ▸ path⟩,low⟩

theorem work (d : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) {f g : (I → X) → ℝ}
    (hf : Phase.Work (dist G w D) O (rs.map serves) f)
    (hg : Phase.Work (weighted w D) O (rs.map serves) g) (z : I → X) :
    (∃ π : Equiv.Perm I, π ∈ G ∧ f z = g (z ∘ π)) ∧
      ∀ π : Equiv.Perm I, π ∈ G → f z ≤ g (z ∘ π) := by
  have low (π : Equiv.Perm I) (hπ : π ∈ G) : f z ≤ g (z ∘ π) := by
    have zero : dist G w D (z ∘ π) z = 0 :=
      le_antisymm ((le_perm G w D _ _ π hπ).trans_eq ((weighted_laws d pos).zero _))
        ((laws G d pos pres).nn _ _)
    obtain ⟨u,path,pay⟩ := project_path G (hg (z ∘ π)).1
    have step : Phase.Path (dist G w D) (z ∘ π) [] z (dist G w D (z ∘ π) z + 0) :=
      .move (.idle _)
    have full := path.join step
    rw [List.append_nil,zero,add_zero,add_zero] at full
    exact ((hf z).2 _ full).trans pay
  obtain ⟨π,hπ,path⟩ := lift_path G pres (hf z).1
  exact ⟨⟨π,hπ,le_antisymm (low π hπ) ((hg _).2 _ path)⟩,low⟩

/-- Lemma 3.1 for arbitrary subgroups and real-valued costs. -/
theorem lemma31 (d : Phase.DistLaws D) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (low : ∀ i, w₀ ≤ w i) (twoI : 2 ≤ Fintype.card I)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) {f : (I → X) → ℝ} {v : Nat → I → X}
    (free : Phase.FreeWork (dist G w D) (rs.map serves) f)
    (ind : Phase.Independent (dist G w D) f v (amount G))
    (bench : FL D (Fintype.card I - 1) rs P) :
    w₀ * P ≤ Phase.sum (fun i => f (v i)) (amount G) := by
  have labelled := (free_iff G d (fun i => hw₀.le.trans (low i)) pres).mp free
  choose start path using fun i => (labelled (v i)).1
  exact bound G D d w w₀ hw₀ low rs start v (fun i => f (v i))
    (fun j _ => path j) P bench twoI pres
    (fun j hj l hl jl => lt_of_not_ge (ind j l hj hl jl.ne))

theorem reduction (d : Phase.DistLaws D) {w₀ c : ℝ}
    (hw₀ : 0 < w₀) (low : ∀ i, w₀ ≤ w i) (twoI : 2 ≤ Fintype.card I)
    (pres : ∀ π ∈ G, ∀ i, w (π i) = w i) (hc : 1 ≤ c)
    (start : LightStartup w D w₀ c) :
    Competitive (weighted w D) serves (fun _ => True) (RSS c (amount G)) := by
  apply Online.reduction d twoI (fun i => hw₀.le.trans (low i)) hc (two G) _ start
  intro seq first last bill paths F bench sep
  exact bound G D d w w₀ hw₀ low seq first last bill paths F bench twoI pres
    (fun j hj l hl jl => (sep j hj l hl jl).trans_le (ge_orbit G w D _ _ pres))


theorem lift_strategy (pres : ∀ π ∈ G, ∀ i, w (π i) = w i)
    {ok : List X → Prop} (closed : Closed ok) {A : Strategy X (I → X)}
    (valid : Valid serves ok O A) :
    ∃ B, Valid serves ok O B ∧
    ∀ seq, ok seq → (∃ π : Equiv.Perm I, π ∈ G ∧ B seq = A seq ∘ π) ∧
      cost (weighted w D) B seq = cost (dist G w D) A seq := by
  let Inv (seq : List X) (z : I → X) (p : ℝ) :=
    (∃ π : Equiv.Perm I, π ∈ G ∧ z = A seq ∘ π) ∧ p = cost (dist G w D) A seq
  refine followInvariant (d:=weighted w D) closed O Inv ⟨⟨1,G.one_mem,valid.1.symm⟩,rfl⟩ ?_
  rintro seq r z t good ⟨⟨π,hπ,rfl⟩,rfl⟩
  obtain ⟨ρ,hρ,eq⟩ := edge G w D (A seq) (A (seq ++ [r])) pres π hπ
  obtain ⟨i,hi⟩ := valid.2 seq r good
  exact ⟨_,⟨ρ.symm i,by simp [hi]⟩,⟨ρ,hρ,rfl⟩,by rw [cost_snoc,eq]⟩

end FlowGroup
