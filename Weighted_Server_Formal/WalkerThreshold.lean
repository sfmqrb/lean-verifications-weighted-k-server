import WalkerPaper

/-! The final sentence of Section 4, including populations smaller than
eight times the allowed number of misses. Copies are distinct members of
Fin M that happen to use identical trajectories. -/
noncomputable section
namespace Paper
open PairBridge WeightedSplice RealWalker

private theorem copies (ids : List Nat) (g : ℕ) :
    ∃ js : List Nat, js.length = g * ids.length ∧
      (∀ p, js.countP p = g * ids.countP p) ∧
      (∀ f : Nat → ℝ, (js.map f).sum = g * (ids.map f).sum) := by
  induction g with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ g ih =>
    obtain ⟨js,l,m,s⟩ := ih
    exact ⟨js ++ ids,by simp [l,Nat.succ_mul],by simp [m,Nat.succ_mul],
      by simp [s,add_mul]⟩

private theorem pick {M : ℕ} (js : List Nat) (h : M ≤ js.length) :
    ∃ f : Fin M → Nat, ((List.finRange M).map f).Sublist js := by
  have eq : (js.take M).length = M := by simp [h]
  have step (is : List Nat) : ∃ f : Fin is.length → Nat, (List.finRange is.length).map f = is :=
    ⟨is.get,List.finRange_map_get is⟩
  have e := step (js.take M)
  rw [eq] at e
  obtain ⟨f,hf⟩ := e
  exact ⟨f,by rw [hf];exact List.take_sublist _ _⟩

private theorem subcost {xs ys : List Nat} (sub : xs.Sublist ys)
    (fee : Nat → ℝ) (hn : ∀ i, 0 ≤ fee i) :
    (xs.map fee).sum ≤ (ys.map fee).sum := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.map_cons,List.sum_cons]
    exact ih.trans (le_add_of_nonneg_left (hn a))
  | cons₂ a _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add_left ih _

private theorem path_nonneg (xs : List ℝ) : 0 ≤ length dist xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons y ys => exact add_nonneg dist_nonneg ih

/-- For M walkers and at most g misses at each request, a uniform
comparison factor exists precisely when M is at least 8g+1. -/
theorem sharp_threshold (M g : ℕ) (hm : 1 ≤ M) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : Type) [MetricSpace X] (V : ℝ), 1 ≤ V →
      ∀ fs : List (Frame (Fin M) X),
        (∀ f ∈ fs, misses (List.finRange M) f ≤ g) →
        ∃ P, WalkerOpt V (fs.map Frame.x) P ∧
          P ≤ C * ∑ i : Fin M, (length dist (fs.map fun f => f.l i) +
            V * length dist (fs.map fun f => f.h i))) ↔ 8 * g + 1 ≤ M := by
  constructor
  · rintro ⟨C,hC,upper⟩
    by_contra h
    obtain ⟨V,ids,fs,P,hv,_,n,m,_,opt,lower⟩ := proposition_4_2 (C*g)
    obtain ⟨js,l,rep,sum⟩ := copies ids g
    obtain ⟨f,sub⟩ := pick (M:=M) js (by rw [l,n,Nat.mul_comm];omega)
    let copy := fun a : Frame Nat ℝ => (⟨a.x,a.l ∘ f,a.h ∘ f⟩ : Frame (Fin M) ℝ)
    have ok : ∀ a ∈ fs.map copy, misses (List.finRange M) a ≤ g := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha

      let p := fun i => b.l i ≠ b.x ∧ b.h i ≠ b.x
      have q := sub.countP_le (p:=fun i => @decide (p i) (Classical.propDecidable _))
      rw [List.countP_map,rep] at q
      change misses (List.finRange M) (copy b) ≤ g * misses ids b at q
      simpa [m b hb] using q
    obtain ⟨Q,qo,pay⟩ := upper ℝ V hv _ ok
    obtain ⟨cs,hs,e⟩ := qo.1
    have pre : P ≤ Q := (opt.2 cs (by simpa [copy,Function.comp_def] using hs)).trans_eq e
    let fee := fun i => length dist (fs.map fun a => a.l i) +
      V * length dist (fs.map fun a => a.h i)
    have s := subcost sub fee (fun _ => add_nonneg (path_nonneg _)
      (mul_nonneg (zero_le_one.trans hv) (path_nonneg _)))
    rw [sum] at s
    rw [←List.toFinset_finRange M,List.sum_toFinset _ (List.nodup_finRange M)] at pay
    rw [mul_assoc] at lower
    apply (not_le.mpr lower)
    apply (pre.trans pay).trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [List.map_map,Function.comp_def,fee,copy] using s
  · intro h
    refine ⟨14,by norm_num,?_⟩
    intro X _ V hv fs few
    exact theorem_4_1 hm V hv fs (fun f hf => by have := few f hf; omega)

end Paper
