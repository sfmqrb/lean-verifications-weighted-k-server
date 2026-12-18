import Std

/-!
The combinatorial part of the circulation proof for arbitrary finite traces.

Once a cut has no entering large arc, a request time is either fully outside,
selected (a inside and b outside), or fully inside. Each solution describes
this cut by a trace listing its chosen serving label at each such time. An
available label has its previous b inside, or has not yet served. Thus the
recursion below counts the actual unit links that enter the cut. Parallel
links across different solutions are counted separately.

The input hypotheses on separation are the discrete consequences of strict
independence and the common request times. This file does not assume or
implement a flow solver, an analytic distance model or an online algorithm.
-/
namespace ServerFlow

inductive Event (α : Type) where
  | outside (i : α)
  | selected (i : α)
  | inside (i : α)

abbrev Trace (α : Type) := List (Event α)

variable {α : Type} [DecidableEq α]

def chosen : Trace α → List α
  | [] => []
  | .outside _ :: t => chosen t
  | .selected i :: t => i :: chosen t
  | .inside _ :: t => chosen t

def entering (avail : List α) : Trace α → Nat
  | [] => 0
  | .outside i :: t => entering (avail.erase i) t
  | .selected i :: t => (if i ∈ avail then 0 else 1) + entering (avail.erase i) t
  | .inside i :: t =>
    if i ∈ avail then entering avail t else 1 + entering (i :: avail) t

/-- One lift supplies at least h-k entering links, with no restriction on k or h. -/
theorem trace_bound (avail : List α) (t : Trace α) :
    (chosen t).length ≤ avail.length + entering avail t := by
  induction t generalizing avail with
  | nil => simp [chosen]
  | cons e t ih =>
    cases e with
    | outside i =>
      have h := ih (avail.erase i)
      simp only [chosen, entering, List.length_erase] at *
      split at h <;> omega
    | selected i =>
      have h := ih (avail.erase i)
      simp only [chosen, entering, List.length_cons, List.length_erase] at *
      by_cases hm : i ∈ avail
      · have hp := List.length_pos_of_mem hm
        simp [hm] at h ⊢
        omega
      · simp [hm] at h ⊢
        omega
    | inside i =>
      have h := ih (i :: avail)
      have g := ih avail
      simp only [chosen, entering, List.length_cons] at *
      split <;> omega

/-- At h=k and zero entering links the assignments are a full permutation. -/
theorem zero_permutation {avail : List α} {t : Trace α}
    (hlen : (chosen t).length = avail.length)
    (hzero : entering avail t = 0) : (chosen t).Perm avail := by
  induction t generalizing avail with
  | nil =>
    simp [chosen] at hlen
    simp [chosen, List.length_eq_zero_iff.mp hlen.symm]
  | cons e t ih =>
    cases e with
    | outside i =>
      simp only [chosen, entering] at *
      by_cases hm : i ∈ avail
      · have h := trace_bound (avail.erase i) t
        have hp := List.length_pos_of_mem hm
        rw [List.length_erase_of_mem hm, hzero] at h
        omega
      · rw [List.erase_of_not_mem hm] at hzero
        exact ih hlen hzero
    | selected i =>
      simp only [chosen, entering, List.length_cons] at *
      by_cases hm : i ∈ avail
      · simp [hm] at hzero
        refine List.cons_perm_iff_perm_erase.mpr ⟨hm, ih ?_ hzero⟩
        rw [List.length_erase_of_mem hm]
        omega
      · simp [hm] at hzero
    | inside i =>
      simp only [chosen, entering] at *
      split at hzero
      · exact ih hlen hzero
      · omega

private theorem len_of_nodup_subset {a b : List α} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp nd
    have hm : x ∈ b := sub (by simp)
    have hs : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro he
        exact hx (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have h := ih hd hs
    have hp := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at h
    simp only [List.length_cons]
    omega

def total (labels : List α) (runs : List (Trace α)) : Nat :=
  (runs.map (entering labels)).sum

private theorem zero_of_total {labels : List α} {runs : List (Trace α)}
    (ht : total labels runs = 0) {t : Trace α} (hm : t ∈ runs) :
    entering labels t = 0 := by
  induction runs with
  | nil => simp at hm
  | cons r rs ih =>
    change entering labels r + total labels rs = 0 at ht
    rcases List.mem_cons.mp hm with he | hr
    · rw [he]; omega
    · exact ih (by omega) hr

/-- A code represents a permutation modulo the permitted relabellings. -/
def Separated {κ : Type} (labels : List α) (code : List α → κ)
    (runs : List (Trace α)) : Prop :=
  runs.Pairwise fun r s =>
    (chosen r).Perm labels → (chosen s).Perm labels →
      code (chosen r) ≠ code (chosen s)

omit [DecidableEq α] in
/-- If every selected list is a permutation, separation gives the pigeonhole bound. -/
private theorem code_bound {κ : Type} [DecidableEq κ] {labels : List α}
    (code : List α → κ) (keys : List κ)
    (cover : ∀ p, p.Perm labels → code p ∈ keys) {runs : List (Trace α)}
    (sep : Separated labels code runs)
    (good : ∀ r ∈ runs, (chosen r).Perm labels) : runs.length ≤ keys.length := by
  let f := fun r => code (chosen r)
  have nd : (runs.map f).Nodup := by
    refine List.pairwise_map.mpr ?_
    unfold Separated at sep
    induction runs with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨hs, ht⟩ := List.pairwise_cons.mp sep
      exact List.pairwise_cons.mpr ⟨fun r hr =>
        hs r hr (good t (by simp)) (good r (by simp [hr])),
        ih ht (fun r hr => good r (by simp [hr]))⟩
  have sub : runs.map f ⊆ keys := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact cover _ (good _ hr)
  simpa using len_of_nodup_subset nd sub

/-- The entire small-arc cut inequality, for any valid orbit codebook. -/
theorem cut_bound {κ : Type} [DecidableEq κ] (labels : List α) (runs : List (Trace α))
    (code : List α → κ) (keys : List κ) (h : Nat)
    (cover : ∀ p, p.Perm labels → code p ∈ keys)
    (two : 2 ≤ runs.length) (many : keys.length < runs.length)
    (times : ∀ r ∈ runs, (chosen r).length = h)
    (sep : Separated labels code runs) :
    h ≤ labels.length - 1 + total labels runs := by
  by_cases he : h = labels.length
  · by_cases hz : total labels runs = 0
    · have good : ∀ r ∈ runs, (chosen r).Perm labels := by
        intro r hr
        exact zero_permutation ((times r hr).trans he) (zero_of_total hz hr)
      have hu := code_bound code keys cover sep good
      omega
    · omega
  · cases runs with
    | nil => simp at two
    | cons r rs =>
      cases rs with
      | nil => simp at two
      | cons s rest =>
        have x := trace_bound labels r
        have y := trace_bound labels s
        rw [times r (by simp)] at x
        rw [times s (by simp)] at y
        change h ≤ labels.length - 1 +
            (entering labels r + (entering labels s + total labels rest))
        omega


def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

/-- Enumerate candidate permutations by picking the next label and erasing it. -/
def words : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, l => l.flatMap (fun i => (words n (l.erase i)).map (i :: ·))

theorem words_length {n : Nat} {l : List α} (hn : l.length = n) :
    (words n l).length = factorial n := by
  induction n generalizing l with
  | zero => simp [words, factorial]
  | succ n ih =>
    rw [words, List.length_flatMap]
    have he :
        (l.map (fun i => ((words n (l.erase i)).map (i :: ·)).length)) =
        (l.map (fun _ => factorial n)) := by
      refine List.map_congr_left ?_
      intro i hi
      rw [List.length_map, ih]
      rw [List.length_erase_of_mem hi, hn]
      omega
    rw [he, List.map_const', List.sum_replicate_nat, hn, factorial]

theorem words_cover {n : Nat} {l p : List α} (hn : l.length = n) (hp : p.Perm l) :
    p ∈ words n l := by
  induction n generalizing l p with
  | zero =>
    have h := hp.length_eq
    have he : p = [] := List.length_eq_zero_iff.mp (h.trans hn)
    simp [he, words]
  | succ n ih =>
    cases p with
    | nil =>
      have h := hp.length_eq
      simp [hn] at h
    | cons i p =>
      obtain ⟨hi, hs⟩ := List.cons_perm_iff_perm_erase.mp hp
      rw [words]
      refine List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨p, ih ?_ hs, rfl⟩⟩
      rw [List.length_erase_of_mem hi, hn]
      omega

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => simp [factorial]
  | succ n ih =>
    rw [factorial]
    exact Nat.mul_pos (by omega) ih

/-- Distinct assignments on the k selected times give the k! + 1 cut estimate. -/
theorem labelled_cut (labels : List α) (runs : List (Trace α)) (h : Nat)
    (many : factorial labels.length < runs.length)
    (times : ∀ r ∈ runs, (chosen r).length = h)
    (sep : Separated labels id runs) :
    h ≤ labels.length - 1 + total labels runs := by
  have hp := factorial_pos labels.length
  refine cut_bound labels runs id (words labels.length labels) h
    (fun _ p => words_cover rfl p) (by omega) ?_ times sep
  rwa [words_length rfl]

/-- For k+1 lifts the only code needed is the selected time assigned to the heavy. -/
theorem heavy_cut (labels : List α) (heavy : α) (runs : List (Trace α)) (h : Nat)
    (hh : heavy ∈ labels)
    (many : labels.length < runs.length)
    (times : ∀ r ∈ runs, (chosen r).length = h)
    (sep : Separated labels (fun p => p.idxOf heavy) runs) :
    h ≤ labels.length - 1 + total labels runs := by
  have hp := List.length_pos_of_mem hh
  refine cut_bound labels runs (fun p => p.idxOf heavy) (List.range labels.length) h
    ?_ (by omega) (by simpa using many) times sep
  intro p hperm
  apply List.mem_range.mpr
  rw [← hperm.length_eq]
  exact List.idxOf_lt_length (hperm.mem_iff.mpr hh)

end ServerFlow

/-!
Exact orbit lifting over a general ordered cost type. The model needs only
an orbit map with a finite list of isometries traversing each fibre. A label
permutation action is an instance. The representative and the tie selection
are fixed in advance, and each lifted state uses only the previous lift and
the next orbit.
-/
namespace ServerOrbit

class Cost (C : Type) extends LE C, Add C, Zero C where
  refl : ∀ x : C, x ≤ x
  total : ∀ x y : C, x ≤ y ∨ y ≤ x
  trans : ∀ {x y z : C}, x ≤ y → y ≤ z → x ≤ z
  antisym : ∀ {x y : C}, x ≤ y → y ≤ x → x = y
  mono : ∀ {x y z t : C}, x ≤ y → z ≤ t → x + z ≤ y + t

structure Space (S Q G C : Type) [Cost C] where
  d : S → S → C
  d_nonneg : ∀ x y, 0 ≤ d x y
  d_zero : ∀ x y, d x y = 0 ↔ x = y
  d_sym : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  proj : S → Q
  rep : Q → S
  section_rep : ∀ q, proj (rep q) = q
  group : List G
  act : G → S → S
  same_fibre : ∀ g x, proj (act g x) = proj x
  transitive : ∀ x y, proj x = proj y → ∃ g ∈ group, act g x = y
  isometry : ∀ g x y, d (act g x) (act g y) = d x y

variable {S Q G C : Type} [Cost C]

private theorem pick_least (f : S → C) (xs : List S) (x : S) :
    ∃ y ∈ x :: xs, ∀ z ∈ x :: xs, f y ≤ f z := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp, by simp [Cost.refl]⟩
  | cons a as ih =>
    obtain ⟨y, hy, hmin⟩ := ih a
    rcases Cost.total (f x) (f y) with h | h
    · refine ⟨x, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact Cost.refl _
      · exact Cost.trans h (hmin z hm)
    · refine ⟨y, List.mem_cons_of_mem x hy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact h
      · exact hmin z hm

namespace Space
variable (M : Space S Q G C)

theorem exists_step (x : S) (q : Q) :
    ∃ y, M.proj y = q ∧ ∀ z, M.proj z = q → M.d x y ≤ M.d x z := by
  obtain ⟨y, hy, hmin⟩ :=
    pick_least (M.d x) (M.group.map (fun g => M.act g (M.rep q))) (M.rep q)
  refine ⟨y, ?_, ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hm
    · exact M.section_rep _
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hm
      rw [M.same_fibre, M.section_rep]
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := M.transitive (M.rep q) z ((M.section_rep q).trans hz.symm)
    exact hmin z (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hg, hgz⟩))

noncomputable def step (x : S) (q : Q) : S := (M.exists_step x q).choose
@[simp] theorem step_proj (x : S) (q : Q) : M.proj (M.step x q) = q :=
  (M.exists_step x q).choose_spec.1

theorem step_min (x : S) (q : Q) {y : S} (hy : M.proj y = q) :
    M.d x (M.step x q) ≤ M.d x y :=
  (M.exists_step x q).choose_spec.2 y hy

theorem compare (x x' : S) (h : M.proj x = M.proj x') (q : Q) :
    M.d x (M.step x q) ≤ M.d x' (M.step x' q) := by
  obtain ⟨g, _, hg⟩ := M.transitive x' x h.symm
  have hq : M.proj (M.act g (M.step x' q)) = q := by rw [M.same_fibre, M.step_proj]
  have hp := M.isometry g x' (M.step x' q)
  rw [hg] at hp
  rw [← hp]
  exact M.step_min x q hq

noncomputable def dist (p q : Q) : C := M.d (M.rep p) (M.step (M.rep p) q)

/-- The optimal transition cost is independent of the current representative. -/
theorem step_cost (x : S) (q : Q) : M.d x (M.step x q) = M.dist (M.proj x) q :=
  Cost.antisym (M.compare _ _ (M.section_rep (M.proj x)).symm q)
    (M.compare _ _ (M.section_rep (M.proj x)) q)

theorem projected (x y : S) : M.dist (M.proj x) (M.proj y) ≤ M.d x y := by
  rw [← M.step_cost]
  exact M.step_min _ _ rfl

theorem dist_nonneg (p q : Q) : 0 ≤ M.dist p q := M.d_nonneg _ _

theorem dist_zero (p q : Q) : M.dist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have he := (M.d_zero _ _).mp (show M.d (M.rep p) (M.step (M.rep p) q) = 0 from h)
    have hh := congrArg M.proj he
    rw [M.section_rep, M.step_proj] at hh
    exact hh
  · rintro rfl
    have ht := M.projected (M.rep p) (M.rep p)
    rw [M.section_rep, (M.d_zero _ _).mpr rfl] at ht
    exact Cost.antisym ht (M.dist_nonneg _ _)

private theorem dist_reverse (p q : Q) : M.dist q p ≤ M.dist p q := by
  have h := M.projected (M.step (M.rep p) q) (M.rep p)
  rw [M.step_proj, M.section_rep, M.d_sym] at h
  exact h

theorem dist_symm (p q : Q) : M.dist p q = M.dist q p :=
  Cost.antisym (M.dist_reverse q p) (M.dist_reverse p q)

theorem dist_triangle (p q r : Q) : M.dist p r ≤ M.dist p q + M.dist q r := by
  let y := M.step (M.rep p) q
  have h := Cost.trans (M.projected (M.rep p) (M.step y r)) (M.d_tri (M.rep p) y (M.step y r))
  have hy : M.proj y = q := M.step_proj _ _
  rw [M.section_rep, M.step_proj, M.step_cost y r, hy] at h
  exact h

def travel {T : Type} (d : T → T → C) (x : T) : List T → C
  | [] => 0
  | y :: ys => d x y + travel d y ys

noncomputable def lift (x : S) : List Q → List S
  | [] => []
  | q :: qs => M.step x q :: lift (M.step x q) qs

theorem lift_projects (x : S) (qs : List Q) : (M.lift x qs).map M.proj = qs := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => simp [lift, ih]

theorem lift_exact (x : S) (qs : List Q) :
    travel M.d x (M.lift x qs) = travel M.dist (M.proj x) qs := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => simp only [lift, travel, ih, M.step_cost, M.step_proj]

theorem project_cheaper (x : S) (xs : List S) :
    travel M.dist (M.proj x) (xs.map M.proj) ≤ travel M.d x xs := by
  induction xs generalizing x with
  | nil => exact Cost.refl _
  | cons y ys ih => exact Cost.mono (M.projected x y) (ih y)

theorem relabel_cost (g : G) (x : S) (xs : List S) :
    travel M.d (M.act g x) (xs.map (M.act g)) = travel M.d x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, travel, M.isometry, ih]

/-- Lifting an input extension leaves all previous decisions unchanged. -/
theorem lift_online (x : S) (qs tail : List Q) :
    ∃ rest, M.lift x (qs ++ tail) = M.lift x qs ++ rest := by
  induction qs generalizing x with
  | nil => exact ⟨M.lift x tail, rfl⟩
  | cons q qs ih =>
    obtain ⟨rest, h⟩ := ih (M.step x q)
    exact ⟨rest, by simp only [List.cons_append, lift, h]⟩

/-- Any predicate on a whole orbit trajectory survives lifting. This includes
service, positions drawn from the union, and restrictions on a terminal orbit. -/
theorem lift_predicate (x : S) (P : List Q → Prop) (qs : List Q) (ok : P qs) :
    P ((M.lift x qs).map M.proj) := by
  rw [M.lift_projects]
  exact ok

/-- With the start fixed, a minimal orbit trajectory yields an optimum among
all labelled trajectories obeying the same constraints after projection. -/
theorem lift_minimal (x : S) (P : List Q → Prop) (qs : List Q)
    (best : ∀ us, P us → travel M.dist (M.proj x) qs ≤ travel M.dist (M.proj x) us)
    (xs : List S) (ok : P (xs.map M.proj)) :
    travel M.d x (M.lift x qs) ≤ travel M.d x xs := by
  rw [M.lift_exact]
  exact Cost.trans (best _ ok) (M.project_cheaper x xs)

end Space
end ServerOrbit
