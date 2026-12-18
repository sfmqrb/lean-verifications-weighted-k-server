import Phase

/-!
Removal of a repeated entry from an actual tuple of potential terms.
A tuple of length m is a stream restricted to indices less than m.
We derive the terms of the two shortened tuples from the original
definition, rather than assuming how their potential values change.
-/
namespace Phase

open Cost

variable {C S : Type} [Cost C]

/-- Actual potential terms of a tuple of states with common f and d. -/
def Terms (b : Scale C) (f : S → C) (d : S → S → C)
    (x : Nat → S) (G : Nat → C) (m : Nat) :=
  ∀ i, i < m → IsTerm b (fun t => f (x t)) (fun t u => d (x t) (x u)) G i

variable {b a : Scale C} {f : S → C} {d : S → S → C}
variable {x y : Nat → S} {G J : Nat → C} {m i j q p : Nat}

/-- A term depends only on its own entry and the set of earlier entries. -/
theorem same_term
    (before : IsTerm b (fun t => f (x t)) (fun t u => d (x t) (x u)) G j)
    (now : y i = x j) (val : J i = G j)
    (forth : ∀ v, v < i → ∃ u, u < j ∧ y v = x u)
    (back : ∀ u, u < j → ∃ v, v < i ∧ y v = x u) :
    IsTerm b (fun t => f (y t)) (fun t u => d (y t) (y u)) J i := by
  by_cases hi : i = 0
  · have hj : j = 0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨v,hv,_⟩ := back 0 (by omega)
      omega
    simp only [IsTerm, if_pos hi, val, now]
    simpa only [IsTerm, if_pos hj] using before
  · have hj : j ≠ 0 := by
      obtain ⟨u,hu,_⟩ := forth 0 (by omega)
      omega
    simp only [IsTerm, if_neg hi, if_neg hj] at before ⊢
    rw [val, now]
    constructor
    · obtain ⟨u,hu,e⟩ := before.1
      obtain ⟨v,hv,h⟩ := back u hu
      exact ⟨v,hv,by rw [h]; exact e⟩
    · intro v hv
      obtain ⟨u,hu,h⟩ := forth v hv
      rw [h]
      exact before.2 u hu

/-- Index map for deleting the later copy. -/
def skipAt (q i : Nat) := if i < q then i else i+1

theorem skip_lt (q : Nat) (h : i < j) : skipAt q i < skipAt q j := by
  unfold skipAt
  split <;> split <;> omega

theorem skip_back (pq : p < q) (eq : x p = x q) (hu : j < skipAt q i) :
    ∃ k, k < i ∧ x (skipAt q k) = x j := by
  unfold skipAt at hu
  by_cases h : j < q
  · exact ⟨j,by split at hu <;> omega,by simp [skipAt,h]⟩
  by_cases he : j = q
  · subst j
    exact ⟨p,by split at hu <;> omega,by rw [skipAt, if_pos pq, eq]⟩
  exact ⟨j-1,by split at hu <;> omega,
    by rw [skipAt, if_neg (by omega), Nat.sub_add_cancel (by omega)]⟩

theorem skip_terms (old : Terms b f d x G m) (pq : p < q) (eq : x p = x q) :
    Terms b f d (fun t => x (skipAt q t)) (fun t => G (skipAt q t)) (m-1) := by
  intro i hi
  apply same_term (i:=i) (y:=fun t => x (skipAt q t)) (J:=fun t => G (skipAt q t)) (old (skipAt q i) (by unfold skipAt; split <;> omega)) rfl rfl
  · exact fun k hk => ⟨skipAt q k,skip_lt q hk,rfl⟩
  · exact fun j hj => skip_back pq eq hj

theorem pick_min (total : ∀ s t : C, s ≤ t ∨ t ≤ s) (v : Nat → C) (hq : 0 < q) :
    ∃ t, t < q ∧ ∀ j, j < q → v t ≤ v j := by
  induction q with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · obtain ⟨t,ht,hm⟩ := ih hn
      rcases total (v t) (v n) with h|h
      · refine ⟨t,by omega,?_⟩
        intro j hj
        by_cases e : j=n
        · rw [e]; exact h
        exact hm _ (by omega)
      · refine ⟨n,by omega,?_⟩
        intro j hj
        by_cases e : j=n
        · rw [e]; exact refl _
        exact Cost.trans h (hm _ (by omega))
    · refine ⟨0,by omega,?_⟩
      intro j hj
      rw [show j=0 by omega]; exact refl _

def fillFrom (q : Nat) (x : Nat → S) (s : S) (i : Nat) := if i < q then x i else s

theorem fill_terms (old : Terms b f d x G m)
    (zero : ∀ s, d s s = 0) (nn : ∀ s t, 0 ≤ d s t) (pq : p < q)
    (least : ∀ j, j < q → f (x p) ≤ f (x j)) :
    Terms b f d (fillFrom q x (x p)) (fillFrom q G 0) (m-1) := by
  intro i hi
  by_cases h : i < q
  · apply same_term (old i (by omega)) (by simp [fillFrom, h]) (by simp [fillFrom, h])
    · exact fun j hj => ⟨j,hj,by simp [fillFrom,show j<q by omega]⟩
    · exact fun j hj => ⟨j,hj,by simp [fillFrom,show j<q by omega]⟩
  · simp only [IsTerm, if_neg (show i ≠ 0 by omega), fillFrom, if_neg h, zero_add]
    constructor
    · refine ⟨p,by omega,?_⟩
      rw [if_pos pq, zero, b.zero, comm, zero_add]
    · intro j hj
      by_cases hjq : j < q
      · rw [if_pos hjq]
        exact Cost.trans (least j hjq) (le_of_add_nn _ (b.nn (nn _ _)))
      · rw [if_neg hjq]
        exact le_of_add_nn _ (b.nn (nn _ _))


theorem term_nonneg (old : Terms b f d x G m) (zero : ∀ s, d s s = 0)
    (pq : p < q) (qm : q < m) (eq : x p = x q) : 0 ≤ G q := by
  have orig := old q qm
  simp only [IsTerm, if_neg (show q ≠ 0 by omega)] at orig
  have target := orig.2 p pq
  rw [eq, zero, b.zero, comm (f (x q)), zero_add] at target
  apply cancel (z := f (x q))
  rw [zero_add]
  exact target

theorem pot_prefix {r : Nat} (h : ∀ i, i < r → G i = J i) :
    potential a G r = potential a J r := by
  unfold potential
  induction r with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem pot_succ (a : Scale C) (G : Nat → C) (n : Nat) :
    potential a G (n+1) = potential a G n + a.iter n (G n) := rfl

theorem fill_value (a : Scale C) (G : Nat → C) (q t : Nat) :
    potential a (fillFrom q G 0) (q+t) = potential a G q := by
  induction t with
  | zero =>
    apply pot_prefix
    intro i hi
    simp [fillFrom, show i < q by omega]
  | succ t ih =>
    rw [← Nat.add_assoc, pot_succ, ih, fillFrom, if_neg (by omega), iter_zero, comm, zero_add]

def tail (a : Scale C) (G : Nat → C) (q t : Nat) :=
  sum (fun v => a.iter (q+v) (G (q+v+1))) t

theorem skip_value (a : Scale C) (G : Nat → C) (q t : Nat) :
    potential a (fun j => G (skipAt q j)) (q+t) = potential a G q + tail a G q t := by
  induction t with
  | zero =>
    unfold tail
    rw [sum, comm, zero_add]
    apply pot_prefix
    intro i hi
    simp [skipAt, show i < q by omega]
  | succ t ih =>
    rw [← Nat.add_assoc, pot_succ, ih]
    unfold tail
    rw [sum, assoc, skipAt, if_neg (by omega)]

theorem commute_iter (a : Scale C) (x : C) (n : Nat) :
    a.iter (n+1) x = a (a.iter n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (a x)

theorem full_value (a : Scale C) (G : Nat → C) (q t : Nat) :
    potential a G (q+1+t) = potential a G q + a.iter q (G q) + a (tail a G q t) := by
  induction t with
  | zero =>
    unfold tail
    rw [sum, a.zero, comm _ 0, zero_add]
    rfl
  | succ t ih =>
    rw [← Nat.add_assoc, pot_succ, ih]
    unfold tail
    rw [sum, a.add, ← assoc, show q + 1 + t = q + t + 1 by omega, commute_iter]

/-- Core tuple shortening theorem. Given a duplicate x_p=x_q with p<q,
there is an actual tuple one entry shorter whose potential does not
increase. Every entry of the result occurs in the original tuple. Both
the deletion and replacement paths have certified minimizing witnesses. -/
theorem shorten_tuple
    (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (zero : ∀ s, d s s = 0) (nn : ∀ s t, 0 ≤ d s t)
    (contraction : ∀ u, u ≤ 0 → u ≤ a u)
    (old : Terms b f d x G m)
    (pq : p < q) (qm : q < m) (eq : x p = x q) :
    ∃ y J, Terms b f d y J (m-1) ∧
      potential a J (m-1) ≤ potential a G m ∧
      ∀ i, i < m-1 → ∃ j, j < m ∧ y i = x j := by
  let t := m - (q + 1)
  have long : m = q+1+t := by unfold t; omega
  have short : m-1 = q+t := by unfold t; omega
  have nonneg : 0 ≤ a.iter q (G q) := by
    have aux := a.iter_mono (term_nonneg old zero pq qm eq) q
    rw [iter_zero] at aux
    exact aux
  have decisions := duplicate (pre := potential a G q) (total (tail a G q t) 0) nonneg contraction
  have full := full_value a G q t
  rw [← long] at full
  rcases decisions with del | rep
  · refine ⟨fun i => x (skipAt q i), fun i => G (skipAt q i), skip_terms old pq eq, ?_, ?_⟩
    · rw [short, skip_value, full]
      exact del
    · intro i hi
      exact ⟨skipAt q i,by unfold skipAt; split <;> omega,rfl⟩
  · obtain ⟨h,hq,minimal⟩ := pick_min total (fun i => f (x i)) (show 0 < q by omega)
    refine ⟨fillFrom q x (x h), fillFrom q G 0, fill_terms old zero nn hq minimal, ?_, ?_⟩
    · rw [short, fill_value, full]
      exact rep
    · intro i hi
      by_cases pre : i < q
      · exact ⟨i,by omega,by simp [fillFrom,pre]⟩
      · exact ⟨h,by omega,by simp [fillFrom,pre]⟩


/-- Appending the start of the phase. The last G term is computed by
minimizing over the earlier entries, including duplicates. -/
theorem append_start {n : Nat} {start : S} {l : Scale C}
    (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (diff : ∀ s t : C, ∃ u, u + t = s)
    (beta : ∀ z, b z = twice (l z))
    (phase : ∀ z, f start ≤ f z + l (d z start))
    (old : Terms b f d x G n) (nn : 0 < n) :
    ∃ i K, i < n ∧ K + l (d (x i) start) ≤ 0 ∧
      Terms b f d (fillFrom n x start) (fillFrom n G K) (n+1) := by
  obtain ⟨i,hi,least⟩ := pick_min total (fun k => f (x k) + b (d (x k) start)) nn
  obtain ⟨K,defK⟩ := diff (f start) (f (x i) + b (d (x i) start))
  refine ⟨i,K,hi,append_term beta defK (phase _),?_⟩
  intro j hj
  by_cases h : j < n
  · apply same_term (old j h) (by simp [fillFrom, h]) (by simp [fillFrom, h])
    · exact fun k hk => ⟨k,hk,by simp [fillFrom,show k<n by omega]⟩
    · exact fun k hk => ⟨k,hk,by simp [fillFrom,show k<n by omega]⟩
  have ej : j = n := by omega
  subst j
  simp only [IsTerm, if_neg (show n ≠ 0 by omega), fillFrom, Nat.lt_irrefl, ↓reduceIte]
  constructor
  · exact ⟨i,hi,by rw [if_pos hi]; exact defK⟩
  · intro k hk
    rw [if_pos hk, ←defK]
    exact add_le (refl _) (least k hk)

theorem appended_value (a : Scale C) (G : Nat → C) (n : Nat) (K : C) :
    potential a (fillFrom n G K) (n+1) = potential a G n + a.iter n K := by
  rw [pot_succ]
  have e : potential a (fillFrom n G K) n = potential a G n :=
    pot_prefix (fun i hi => by simp [fillFrom,hi])
  rw [e, fillFrom, if_neg (by omega)]

/-- Complete dependent-case reduction *after* the tuple comparison. In
the notation of the paper x is the predecessor tuple y with one entry
changed to a copy of another. z lists the unmodified predecessors and
bad identifies the altered entry. H is the sum of h_i, and the regular
terms pay at least λu_i for all i ≠ bad. The witness for the appended
term is always chargeable, whichever of the duplicates is later. -/
theorem compression_gain {z : Nat → S} {l : Scale C}
    {start : S} {old new H P : C} {u : Nat → C} {bad good : Nat}
    (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (diff : ∀ s t : C, ∃ w, w + t = s)
    (zero : ∀ s, d s s = 0) (nn : ∀ s t, 0 ≤ d s t)
    (contraction : ∀ w, w ≤ 0 → w ≤ a w)
    (beta : ∀ w, b w = twice (l w))
    (phase : ∀ v, f start ≤ f v + l (d v start))
    (minOld : ∀ y J, Terms b f d y J m → old ≤ potential a J m)
    (terms : Terms b f d x G m)
    (hg : good < m) (hb : bad < m) (ne : good ≠ bad)
    (dup : x bad = z good) (reg : ∀ i, i < m → i ≠ bad → x i = z i)
    (comparison : potential a G m + a.iter (m-1) H ≤ new)
    (pays : ∀ i, i < m → i ≠ bad → l (u i) ≤ H)
    (route : ∀ i, i < m → P ≤ d (z i) start + u i) :
    old + a.iter (m-1) (l P) ≤ new := by
  have e : x bad = x good := dup.trans (reg good hg ne).symm
  have shortened : ∃ y J, Terms b f d y J (m-1) ∧
      potential a J (m-1) ≤ potential a G m ∧
      ∀ i, i < m-1 → ∃ j, j < m ∧ y i = x j := by
    by_cases h : good < bad
    · exact shorten_tuple total zero nn contraction terms h hb e.symm
    · exact shorten_tuple total zero nn contraction terms (by omega : bad < good) hg e
  obtain ⟨y,J,ty,short,origin⟩ := shortened
  obtain ⟨i,K,hi,small,valid⟩ := append_start total diff beta phase ty (by omega)
  obtain ⟨k,hk,eq⟩ := origin i hi
  have lift : ∃ j, j < m ∧ j ≠ bad ∧ y i = z j := by
    by_cases h : k = bad
    · exact ⟨good,hg,ne,eq.trans (h ▸ dup)⟩
    · exact ⟨k,hk,h,eq.trans (reg k hk h)⟩
  obtain ⟨j,hj,hjb,ey⟩ := lift
  have min := minOld (fillFrom (m-1) y start) (fillFrom (m-1) J K) (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at valid
    exact valid)
  have extend := appended_value a J (m-1) K
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at extend
  rw [extend] at min
  rw [ey] at small
  exact dependent_gain short min comparison (pays j hj hjb) small (route j hj)


/-- A finite family supports at least one optimal last service state for
each possible endpoint. This is the finiteness premise of the paper. -/
def Supports (f : S → C) (d : S → S → C) (s : Nat → S) (n : Nat) :=
  ∀ t, ∃ i, i < n ∧ f t = f (s i) + d (s i) t

/-- Existence of a work-function minimizer, service at the last request
and the phase-start inequality. The objective is minimized over all
states, including ones outside the finite support. -/
theorem work_minimizer {n : Nat} {s : Nat → S} {l : Scale C} {serves : S → Prop}
    (total : ∀ x y : C, x ≤ y ∨ y ≤ x)
    (tri : ∀ u v w, d u w ≤ d u v + d v w)
    (sym : ∀ u v, d u v = d v u)
    (nn : ∀ u v, 0 ≤ d u v)
    (nonexp : ∀ z, 0 ≤ z → l z ≤ z)
    (support : Supports f d s n) (valid : ∀ i, i < n → serves (s i)) (B : S) :
    ∃ A, serves A ∧ (∀ t, f A + l (d B A) ≤ f t + l (d B t)) ∧
      ∀ t, f A ≤ f t + l (d A t) := by
  obtain ⟨k,hk,_⟩ := support B
  obtain ⟨i,hi,least⟩ := pick_min total (fun j => f (s j) + l (d B (s j))) (show 0<n by omega)
  have min (t : S) : f (s i) + l (d B (s i)) ≤ f t + l (d B t) := by
    obtain ⟨j,hj,eq⟩ := support t
    calc
      _ ≤ f (s j) + l (d B (s j)) := least j hj
      _ ≤ f (s j) + l (d B t + d t (s j)) := add_le (refl _) (l.mono (tri _ _ _))
      _ = f (s j) + l (d (s j) t) + l (d B t) := by rw [l.add, sym t (s j)]; ac_rfl
      _ ≤ f (s j) + d (s j) t + l (d B t) := add_le (add_le (refl _) (nonexp _ (nn _ _))) (refl _)
      _ = _ := by rw [← eq]
  exact ⟨s i, valid i hi, min, fun t => phase_start (min t) (tri _ _ _)⟩

theorem terms_exist (b : Scale C) (f : S → C) (d : S → S → C) (x : Nat → S)
    (total : ∀ v w : C, v ≤ w ∨ w ≤ v)
    (diff : ∀ v w : C, ∃ u, u + w = v) (m : Nat) :
    ∃ G, Terms b f d x G m := by
  have pointwise (i : Nat) : ∃ g : C,
      IsTerm b (fun j => f (x j)) (fun j k => d (x j) (x k)) (fun _ => g) i := by
    by_cases h : i=0
    · exact ⟨f (x i),by simp only [IsTerm,if_pos h]⟩
    obtain ⟨j,hj,least⟩ := pick_min total (fun k => f (x k) + b (d (x k) (x i))) (show 0<i by omega)
    obtain ⟨g,hg⟩ := diff (f (x i)) (f (x j) + b (d (x j) (x i)))
    refine ⟨g,?_⟩
    simp only [IsTerm, if_neg h]
    refine ⟨⟨j,hj,hg⟩,?_⟩
    intro k hk
    exact Cost.trans (show f (x i) ≤ g + (f (x j) + b (d (x j) (x i))) by rw [hg]; exact refl _)
      (add_le (refl _) (least k hk))
  let G := fun i => Classical.choose (pointwise i)
  refine ⟨G,?_⟩
  intro i _
  have e := Classical.choose_spec (pointwise i)
  simpa only [IsTerm, G] using e

private def cube (s : Nat → S) (n : Nat) : Nat → List (Nat → S)
  | 0 => [fun _ => s 0]
  | k+1 => (cube s n k).flatMap (fun y =>
       (List.range n).map (fun j t => if t = k then s j else y t))

private theorem cube_cover {n : Nat} {s : Nat → S} {v : Nat → Nat}
    (avail : ∀ i, i < m → v i < n) :
    ∃ y ∈ cube s n m, ∀ i, i < m → y i = s (v i) := by
  induction m with
  | zero => exact ⟨fun _ => s 0,by simp [cube],fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨y,hy,h⟩ := ih (fun i hi => avail i (by omega))
    refine ⟨fun t => if t = k then s (v k) else y t,?_,?_⟩
    · rw [cube]
      exact List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr
        ⟨v k,List.mem_range.mpr (avail k (by omega)),rfl⟩⟩
    · intro i hi
      by_cases e : i=k
      · subst i; simp
      simp only [if_neg e]
      exact h i (by omega)

private theorem pick_list {A : Type} (total : ∀ v w : C, v ≤ w ∨ w ≤ v)
    (cost : A → C) (L : List A) (ne : ∃ a, a ∈ L) :
    ∃ x ∈ L, ∀ y ∈ L, cost x ≤ cost y := by
  induction L with
  | nil => simp at ne
  | cons x xs ih =>
    by_cases rest : ∃ a, a ∈ xs
    · obtain ⟨z,hz,small⟩ := ih rest
      rcases total (cost x) (cost z) with first | last
      · refine ⟨x,by simp,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact refl _
        exact Cost.trans first (small u hu)
      · refine ⟨z,by simp [hz],?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact last
        exact small u hu
    · refine ⟨x,by simp,?_⟩
      intro u hu
      have e := (List.mem_cons.mp hu).resolve_right (fun p => rest ⟨u,p⟩)
      rw [e]
      exact refl _


/-- The work function's finite last-state support gives a global potential
minimizer, even on an infinite metric. Every tuple y is compared against
a tuple from the enumerated finite cube; no uniqueness of witnesses or
attainment of an infimum over an infinite type is assumed. -/
theorem potential_minimizer {s : Nat → S} {n : Nat}
    (total : ∀ x y : C, x ≤ y ∨ y ≤ x)
    (diff : ∀ v w : C, ∃ u, u + w = v)
    (tri : ∀ u v w, d u w ≤ d u v + d v w)
    (sym : ∀ u v, d u v = d v u)
    (nn : ∀ u v, 0 ≤ d u v)
    (parameters : ∀ z, a (z + z) + b (five z) = z)
    (support : Supports f d s n) (m : Nat) :
    ∃ x G, Terms b f d x G m ∧
      ∀ y J, Terms b f d y J m → potential a G m ≤ potential a J m := by
  let all := fun x => terms_exist b f d x total diff m
  let build := fun x => Classical.choose (all x)
  have valid (x : Nat → S) : Terms b f d x (build x) m := Classical.choose_spec (all x)
  obtain ⟨k,hk,_⟩ := support (s 0)
  obtain ⟨v,hv,_⟩ := cube_cover (s := s) (v := fun _ => k) (m := m) (fun _ _ => hk)
  obtain ⟨x,_,min⟩ := pick_list total (fun w => potential a (build w) m) (cube s n m) ⟨v,hv⟩
  refine ⟨x,build x,valid x,?_⟩
  intro y J ty
  let idx := fun i => Classical.choose (support (y i))
  have chosen (i) : idx i < n ∧ f (y i) = f (s (idx i)) + d (s (idx i)) (y i) :=
    Classical.choose_spec (support (y i))
  obtain ⟨w,hw,eq⟩ := cube_cover (s := s) (m := m) (v := idx) (fun i _ => (chosen i).1)
  apply Cost.trans (min w hw)
  let dd := fun i => d (w i) (y i)
  let h := fun i => Classical.choose (diff (dd i) (b (dd i)))
  have defh (i : Nat) : h i + b (dd i) = dd i := Classical.choose_spec (diff _ _)
  have control (i : Nat) : dd i ≤ five (dd i) := by
    have t : 0 ≤ dd i := nn _ _
    exact Cost.trans (le_of_add_nn _ t) (Cost.trans (le_of_add_nn _ (nn_add t t)) (le_of_add_nn _ t))
  have bound : potential a (build w) m + a.iter (m-1) (sum h m) ≤ potential a J m := by
    refine compare (d:=dd) (delta:=dd) parameters (valid w) ty ?_ ?_
      (fun i _ => defh i) (fun i _ => nn _ _) (fun i _ => nn _ _) (fun i _ => control i)
    · intro i _ j _
      dsimp only [dd]
      calc
        _ ≤ d (y j) (w i) + d (w i) (y i) := tri _ _ _
        _ ≤ d (y j) (w j) + d (w j) (w i) + d (w i) (y i) :=
          add_le (tri _ _ _) (refl _)
        _ = _ := by rw [sym (y j) (w j), comm (d (w j) (y j))]
    · intro i hi
      unfold dd
      rw [eq i hi]
      exact (chosen i).2.symm
  have hp : 0 ≤ sum h m := sumNN (fun i _ =>
    short_nonnegative parameters (nn _ _) (control i) (defh i))
  have hp' := a.iter_mono hp (m-1)
  rw [iter_zero] at hp'
  exact Cost.trans (le_of_add_nn _ hp') bound

end Phase
