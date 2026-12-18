import BypassLex
import Star

/-!
The precise projected Bal strategies, dyadic combiner, and lexicographic
transformation on the paper's star. No ambient-space extension or final
lazy simulation enters this policy.
-/
noncomputable section
namespace Online.Star
open By.Lex (Same)
open LexBalance (Seen)
open scoped Classical
variable {X : Type} {d e f g : X → X → ℝ}

theorem star_separated (b : ℕ → Price) (x y : Option ℕ) (h : distance b x y = 0) : x = y := by
  by_contra ne
  rw [distance,if_neg ne] at h
  cases x with
  | none =>
    cases y with
    | none => contradiction
    | some j => exact (b j).property.ne' (by simpa [radius] using h)
  | some i =>
    cases y with
    | none => exact (b i).property.ne' (by simpa [radius] using h)
    | some j => exact (add_pos (b i).property (b j).property).ne' h

theorem segment_legal {rs : List (Request X)} (s : Segment rs) :
    By.Legal left right bit none rs := by
  let b := fun _ : ℕ => (⟨1,by norm_num⟩ : Price)
  refine ⟨?_,?_⟩
  · intro r _
    cases r with
    | reset => simp [left,right,bit]
    | ask g x m => cases m <;> simp [left,right,bit]
  · have c := (List.chain'_map (observe b)).mp (observed b s).2
    apply c.imp
    intro r t h
    change embed b (bit r) = none ∨ embed b (bit t) = none ∨ embed b (bit r) = embed b (bit t) at h
    rcases h with h|h|h
    · exact Or.inl ((forget_embed _ _).symm.trans (congrArg forget h))
    · exact Or.inr (Or.inl ((forget_embed _ _).symm.trans (congrArg forget h)))
    · exact Or.inr (Or.inr (by simpa only [forget_embed] using congrArg forget h))

def algorithm (mx : Phase.DistLaws d) (my : Phase.DistLaws e) (b : ℕ → Price) :=
  By.Lex.policy mx my (laws b) left right bit none

theorem algorithm_local (mx : Phase.DistLaws d) (my : Phase.DistLaws e)
    (nx : Phase.DistLaws f) (ny : Phase.DistLaws g)
    (b c : ℕ → Price) (O : Config X) (rs : List (Request X)) (live : Segment rs)
    (hx : Same d f left O.1.1 rs) (hy : Same e g right O.1.2 rs)
    (init : ∀ i, O.2 = some i → b i = c i)
    (reqs : ∀ r ∈ rs, ∀ i, bit r = some i → b i = c i) :
    By.Lex.Known left right bit O rs (algorithm mx my b O rs) ∧
    algorithm mx my b O rs = algorithm nx ny c O rs := by
  have rad (a : Option ℕ) (h : Seen (fun r => some (bit r)) O.2 rs a) :
      radius b a = radius c a := by
    cases a with
    | none => rfl
    | some i =>
      have eq : b i = c i := by
        rcases h with h|⟨r,hr,h⟩
        · exact init _ h.symm
        · exact reqs _ hr _ (Option.some.inj h)
      simp [radius,eq]
  apply By.Lex.invariant (O:=O) mx my (laws b) nx ny (laws c) (segment_legal live) hx hy
  intro a p ha hp
  simp only [distance,rad a ha,rad p hp]

theorem algorithm_bound (mx : Phase.DistLaws d) (my : Phase.DistLaws e)
    (sx : ∀ x y, d x y = 0 → x = y) (sy : ∀ x y, e x y = 0 → x = y) :
    Bound d e (algorithm mx my) := by
  intro b O
  obtain ⟨valid,pay⟩ := By.Lex.competitive mx my (laws b) sx sy (star_separated b)
    left right bit none O
  refine ⟨⟨valid.1,fun _ _ h => valid.2 _ _ (segment_legal h)⟩,?_,?_⟩
  · intro rs live
    exact (algorithm_local mx my mx my b b O rs live (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)).1
  · intro rs cs live service
    have h := segment_legal live
    obtain ⟨t,opt⟩ := (By.regular mx my (laws b) O rs h).1
    apply (pay rs h _ opt).trans
    exact mul_le_mul_of_nonneg_left (((opt_iff_route (By.metric mx my (laws b))).mp opt).2 cs service)
      (by norm_num)

/-- Extend the strategy to inadmissible inputs so that hidden prices have
no effect there either. Every prefix of a segment is a segment. -/
def total (mx : Phase.DistLaws d) (my : Phase.DistLaws e)
    (b : ℕ → Price) (O : Config X) (rs : List (Request X)) :=
  if Segment rs then algorithm mx my b O rs else O

theorem total_hidden (mx : Phase.DistLaws d) (my : Phase.DistLaws e) :
    Hidden (total mx my) := by
  intro b c O rs init reqs
  unfold total
  split
  next h => exact (algorithm_local mx my mx my b c O rs h
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) init reqs).2
  next => rfl

theorem total_bound (mx : Phase.DistLaws d) (my : Phase.DistLaws e)
    (sx : ∀ x y, d x y = 0 → x = y) (sy : ∀ x y, e x y = 0 → x = y) :
    Bound d e (total mx my) := by
  intro b O
  have eq (rs) (live : Segment rs) : total mx my b O rs = algorithm mx my b O rs :=
    if_pos live
  have price (rs) (live : Segment rs) :
      cost (By.dist d e (distance b)) (total mx my b O) rs =
      cost (By.dist d e (distance b)) (algorithm mx my b O) rs := by
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      rw [cost_snoc,cost_snoc,ih (prev_segment live),eq _ live,eq _ (prev_segment live)]
  obtain ⟨valid,seen,pay⟩ := algorithm_bound mx my sx sy b O
  have empty : Segment ([] : List (Request X)) := ⟨[],[.reset 0],.first (.done 0)⟩
  refine ⟨⟨(eq _ empty).trans valid.1,?_⟩,?_,?_⟩
  · intro rs r live
    rw [eq _ live]
    exact valid.2 rs r live
  · intro rs live
    rw [eq _ live]
    exact seen rs live
  · intro rs cs live serves
    rw [price rs live]
    exact pay rs cs live serves

/-- Theorem 5.4 for the particular strategy in the text, including both
levels of lexicographic tie-breaking and the actual three-candidate pool. -/
theorem theorem_5_4_exact (m : Phase.DistLaws d) (sep : ∀ x y, d x y = 0 → x = y)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let A := total (scaled_laws m hu.le) (scaled_laws m hv.le)
    Hidden A ∧ Bound (fun x y => u*d x y) (fun x y => v*d x y) A := by
  exact ⟨total_hidden _ _,total_bound _ _
    (fun x y h => sep x y ((mul_eq_zero.mp h).resolve_left hu.ne'))
    (fun x y h => sep x y ((mul_eq_zero.mp h).resolve_left hv.ne'))⟩

end Online.Star
