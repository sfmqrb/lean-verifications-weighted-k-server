import RealSharp
import Game

/-!
Section 4 in ordinary list semantics. A configuration is a pair of points,
indexed by false (light) and true (heavy). The cost sums only the steps
between successive service times. The free optimum is compared against
every such list of configurations.
-/
noncomputable section
namespace Paper
open PairBridge WeightedSplice RealWalker

variable {X : Type} [MetricSpace X]

def walkerMetric (X : Type) [MetricSpace X] : Transfer.Dist X ℝ :=
  ⟨dist,dist_self,dist_comm,dist_triangle⟩

def walkerCost (V : ℝ) (cs : List (Pair X)) : ℝ :=
  length dist (cs.map fun x => x false) + V * length dist (cs.map fun x => x true)

def WalkerOpt (V : ℝ) (rs : List X) (P : ℝ) : Prop :=
  (∃ cs, List.Forall₂ Online.serves rs cs ∧ walkerCost V cs = P) ∧
    ∀ cs, List.Forall₂ Online.serves rs cs → P ≤ walkerCost V cs

theorem walker_opt [Nonempty X] {V : ℝ} (hv : 1 ≤ V) (rs : List X) (P : ℝ)
    (h : benchmark (walkerMetric X) V rs P) : WalkerOpt V rs P := by
  have law := two_laws (walkerMetric X) 1 V zero_le_one (zero_le_one.trans hv)
  obtain ⟨⟨x,cs,serv,pay⟩,minimum⟩ := (Online.free_iff_route law).mp h
  have upper (ys : List (Pair X)) (hs : List.Forall₂ Online.serves rs ys) :
      P ≤ walkerCost V ys := by
    change P ≤ length (walkerMetric X).d (ys.map fun t => t false) +
      V * length (walkerMetric X).d (ys.map fun t => t true)
    rw [←pair_length]
    cases ys with
    | nil => exact minimum x [] hs
    | cons a ys =>
      have h' := minimum a (a::ys) hs
      rw [Online.walk,law.zero,zero_add] at h'
      rw [length_walk]
      exact h'
  refine ⟨⟨cs,serv,le_antisymm ?_ (upper cs serv)⟩,upper⟩
  have h' := (length_drop law x cs).trans_eq pay
  rw [pair_length] at h'
  exact h'

/-- Theorem 4.1 with a population indexed by Fin M. Each frame gives
one request and the positions of all M walkers at that service time. -/
theorem theorem_4_1 {M : ℕ} (m : 1 ≤ M) (V : ℝ) (hv : 1 ≤ V)
    (fs : List (Frame (Fin M) X))
    (few : ∀ f ∈ fs, 8 * misses (List.finRange M) f < M) :
    ∃ P, WalkerOpt V (fs.map Frame.x) P ∧
      P ≤ 14 * ∑ i : Fin M, (length dist (fs.map fun f => f.l i) +
        V * length dist (fs.map fun f => f.h i)) := by
  by_cases e : fs = []
  · subst fs
    refine ⟨0,⟨⟨[],.nil,by simp [walkerCost,length]⟩,?_⟩,by simp [length]⟩
    intro cs h
    cases h
    simp [walkerCost,length]
  haveI : Nonempty X := ⟨(fs.head e).x⟩
  obtain ⟨P,h,le⟩ := RealWalker.weightedSplicing (walkerMetric X) V hv
    (List.finRange M) (by simpa using m) fs (by simpa using few)
  refine ⟨P,walker_opt hv _ _ h,?_⟩
  rw [←List.toFinset_finRange M,List.sum_toFinset _ (List.nodup_finRange M)]
  exact le

/-- Proposition 4.2 with arbitrary real ratio C. The competitor in WalkerOpt
can use arbitrary positions in the real line, including points outside the
four-element list supporting the input. -/
theorem proposition_4_2 (C : ℝ) :
    ∃ (V : ℝ) (ids : List Nat) (fs : List (Frame Nat ℝ)) (P : ℝ),
      1 ≤ V ∧ ids.Nodup ∧ ids.length = 8 ∧
      (∀ f ∈ fs, misses ids f = 1) ∧
      (∃ points : List ℝ, points.Nodup ∧ points.length = 4 ∧
        ∀ f ∈ fs, f.x ∈ points ∧ ∀ i ∈ ids, f.l i ∈ points ∧ f.h i ∈ points) ∧
      WalkerOpt V (fs.map Frame.x) P ∧
      C * (ids.map (fun i => length dist (fs.map fun f => f.l i) +
        V * length dist (fs.map fun f => f.h i))).sum < P := by
  obtain ⟨V,ids,fs,P,hv,nd,n8,few,pts,h,lower⟩ := RealWalker.sharp C
  have same : realLine = walkerMetric ℝ := by
    unfold realLine walkerMetric
    congr
  rw [same] at h lower
  exact ⟨V,ids,fs,P,hv,nd,n8,few,pts,walker_opt hv _ _ h,lower⟩

end Paper
