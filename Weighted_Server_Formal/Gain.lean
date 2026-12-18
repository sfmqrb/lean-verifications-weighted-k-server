import Compression

/-!
Potential gain on one refusal, from hypotheses on the work-function values.
Theorem Phase.refusal_gain uses metric distances, abstract signed scalar
arithmetic, a minimizing tuple after the refusal, and a lower bound on all
old tuples. The existence of such minima from finite last-service support
is proved in Compression. The online hypotheses are the refused copy's
cost, its bound for strictly independent tuples, the phase-start inequality
and the optimal-path splitting data (predecessor, suffix cost, route bound).
No discretization or bound on the number of states is needed.
-/
namespace Phase
open Cost

variable {C S : Type} [Cost C]

/-- Algebraic properties used for the phase gain, with a = α, b = β, l = λ. -/
structure Laws (a b l : Scale C) : Prop where
  total : ∀ v w : C, v ≤ w ∨ w ≤ v
  diff : ∀ v w : C, ∃ u, u + w = v
  parameters : ∀ w, a (w+w) + b (five w) = w
  beta : ∀ w, b w = twice (l w)
  reflect : ∀ v w, a v ≤ a w → v ≤ w
  contraction : ∀ w, w ≤ 0 → w ≤ a w

/-- Pseudometric data suffice for the potential comparison and phase gain. -/
structure DistLaws (d : S → S → C) : Prop where
  nn : ∀ u v, 0 ≤ d u v
  zero : ∀ u, d u u = 0
  sym : ∀ u v, d u v = d v u
  tri : ∀ u v w, d u w ≤ d u v + d v w

variable {a b l : Scale C} {d : S → S → C} {f g : S → C}
variable {x y : Nat → S} {J : Nat → C} {m : Nat}

theorem five_add (u v : C) : five (u + v) = five u + five v := by
  unfold five; ac_rfl

theorem five_large {u : C} (h : 0 ≤ u) : u ≤ five u :=
  Cost.trans (le_of_add_nn _ h) (Cost.trans (le_of_add_nn _ (nn_add h h)) (le_of_add_nn _ h))

theorem five_nn {u : C} (total : ∀ x y : C, x ≤ y ∨ y ≤ x) (h : 0 ≤ five u) : 0 ≤ u := by
  rcases total 0 u with e|e
  · exact e
  · have twiceLE := add_le e e
    rw [zero_add] at twiceLE
    have fourLE := add_le twiceLE twiceLE
    rw [zero_add] at fourLE
    have aux := add_le fourLE (refl u)
    rw [zero_add] at aux
    exact Cost.trans h aux

/-- Construct term and charge arrays for any comparison with d_i ≤ 5Δ_i. -/
theorem compare_tuple (laws : Laws a b l) (metric : DistLaws d)
    (after : Terms b g d x J m)
    {delta : Nat → C}
    (eq : ∀ i, i < m → f (y i) + delta i = g (x i))
    (short : ∀ i, i < m → d (x i) (y i) ≤ five (delta i)) :
    ∃ G h, Terms b f d y G m ∧ (∀ i, i < m → h i + b (d (x i) (y i)) = delta i) ∧
      (∀ i, i < m → 0 ≤ h i) ∧
      potential a G m + a.iter (m-1) (sum h m) ≤ potential a J m := by
  obtain ⟨G,before⟩ := terms_exist b f d y laws.total laws.diff m
  let h := fun i => Classical.choose (laws.diff (delta i) (b (d (x i) (y i))))
  have defh (i) : h i + b (d (x i) (y i)) = delta i := Classical.choose_spec (laws.diff _ _)
  have nn (i) (hi : i < m) : 0 ≤ delta i :=
    five_nn laws.total (Cost.trans (metric.nn _ _) (short i hi))
  refine ⟨G,h,before,fun i _ => defh i,
    fun i hi => short_nonnegative laws.parameters (nn i hi) (short i hi) (defh i),?_⟩
  refine compare (d:=fun i => d (x i) (y i)) laws.parameters before after ?_
    eq (fun i _ => defh i) (fun i _ => metric.nn _ _) nn short
  intro i _ j _
  dsimp only
  calc
    _ ≤ d (x j) (y i) + d (y i) (x i) := metric.tri _ _ _
    _ ≤ d (x j) (y j) + d (y j) (y i) + d (y i) (x i) :=
      add_le (metric.tri _ _ _) (refl _)
    _ = _ := by rw [metric.sym (y i) (x i), comm (d (x j) (y j))]

/-- Flatness for any minimizing tuple, by changing a single entry. -/
theorem tuple_flat (laws : Laws a b l) (metric : DistLaws d)
    (after : Terms b g d x J m)
    (minimal : ∀ y K, Terms b g d y K m → potential a J m ≤ potential a K m)
    {p q : Nat} (hp : p < m) :
    five (g (x p)) ≤ five (g (x q)) + d (x p) (x q) := by
  obtain ⟨w,hw⟩ := laws.diff (g (x p)) (g (x q))
  rw [comm] at hw
  rw [← hw, five_add]
  apply add_le (refl _)
  rcases laws.total (five w) (d (x p) (x q)) with e|e
  · exact e
  let y := fun i => if i=p then x q else x i
  let delta := fun i => if i=p then w else (0:C)
  have eq (i : Nat) (_ : i < m) : g (y i) + delta i = g (x i) := by
    by_cases t : i=p
    · subst i; simpa only [y,delta,↓reduceIte] using hw
    simp only [y,delta,if_neg t,comm _ (0:C),zero_add]
  have short (i : Nat) (_ : i < m) : d (x i) (y i) ≤ five (delta i) := by
    by_cases t : i=p
    · subst i; simpa only [y,delta,↓reduceIte] using e
    simp only [y,delta,if_neg t,metric.zero,five,zero_add]
    exact refl _
  obtain ⟨G,h,before,hh,nn,bound⟩ := compare_tuple laws metric after eq short
  have changed : h p + b (d (x p) (x q)) = w := by
    simpa only [y,delta,↓reduceIte] using hh p hp
  exact flat laws.parameters laws.reflect (metric.nn _ _) changed (minimal _ _ before)
    (Cost.trans (add_le (refl _) (a.iter_mono (itemLeSum hp nn) _)) bound)

/-- The cost threshold in the independent case, including the refused move. -/
theorem threshold (laws : Laws a b l) {c gamma : Scale C} {P U : C}
    (positive : ∀ x y, c x ≤ c y → x ≤ y)
    (commutes : ∀ x, b (c x) = c (b x))
    (parameter : ∀ x, gamma x + c (l x) = c x + b (gamma x))
    (room : gamma P ≤ c (P+U)) :
    l P + b U ≤ U := by
  obtain ⟨t,eq⟩ := laws.diff (c (P + U)) (gamma P)
  have tn : 0 ≤ t := by
    apply cancel (z:= gamma P)
    rw [eq,zero_add]; exact room
  have small : b t ≤ t := by
    calc
      _ ≤ b (five t) := b.mono (five_large tn)
      _ ≤ a (t+t) + b (five t) := by
        simpa only [zero_add] using add_le (a.nn (nn_add tn tn)) (refl (b (five t)))
      _ = t := laws.parameters t
  have aux : gamma P + b (c (P+U)) ≤ c (P+U) + b (gamma P) := by
    rw [← eq,b.add,← assoc,comm (gamma P) (b t)]
    exact add_le (add_le small (refl _)) (refl _)
  apply positive
  apply cancel (z:= c P + b (gamma P))
  calc
    _ = gamma P + b (c (P+U)) := by
      rw [← parameter, commutes, b.add, laws.beta P, c.add, c.add, twice, c.add]
      ac_rfl
    _ ≤ _ := aux
    _ = _ := by rw [c.add]; ac_rfl


/-- Pairwise strict independence, with w the free-start work function. -/
def Independent (d : S → S → C) (w : S → C) (x : Nat → S) (m : Nat) :=
  ∀ p q, p < m → q < m → p ≠ q → ¬d (x p) (x q) ≤ w (x p) + w (x q)

/-- Full one-refusal potential gain. Given the phase-start work property, the
cost of the copy including the refused move, its upper bound on independent
tuples, and the splitting of optimal paths at the phase boundary, the increase
in minimum potential is at least α^(m−1) λ P. The minimum after the phase is
attained by x. The hypotheses on c and gamma express c>0, commutation of
scalar multiplication, and gamma(1−2λ)=c(1−λ). -/
theorem refusal_gain (laws : Laws a b l) (metric : DistLaws d)
    {w : S → C} {c gamma : Scale C} {P actual old : C}
    {start : S}
    (positive : ∀ v u, c v ≤ c u → v ≤ u)
    (commutes : ∀ v, b (c v) = c (b v))
    (parameter : ∀ v, gamma v + c (l v) = c v + b (gamma v))
    (phase : ∀ v, f start ≤ f v + l (d v start))
    (minOld : ∀ y G, Terms b f d y G m → old ≤ potential a G m)
    (after : Terms b g d x J m)
    (minimal : ∀ y K, Terms b g d y K m → potential a J m ≤ potential a K m)
    (splitPath : ∀ s, ∃ z u, f z + u = g s ∧ d s z ≤ u ∧ w s ≤ u ∧ P ≤ d z start + u)
    (refusal : gamma P ≤ actual)
    (condition : ∀ v, Independent d w v m → actual ≤ c (P + sum (fun i => w (v i)) m)) :
    old + a.iter (m-1) (l P) ≤ potential a J m := by
  classical
  let z := fun i => Classical.choose (splitPath (x i))
  let step := fun i => Classical.choose_spec (splitPath (x i))
  let u := fun i => Classical.choose (step i)
  have spec (i) : f (z i) + u i = g (x i) ∧ d (x i) (z i) ≤ u i ∧
        w (x i) ≤ u i ∧ P ≤ d (z i) start + u i := Classical.choose_spec (step i)
  have near (i) : d (x i) (z i) ≤ five (u i) :=
    Cost.trans (spec i).2.1 (five_large (Cost.trans (metric.nn _ _) (spec i).2.1))
  by_cases ind : Independent d w x m
  · obtain ⟨G,h,terms,hh,_,comparison⟩ := compare_tuple laws metric after
      (fun i _ => (spec i).1) (fun i _ => near i)
    have room := Cost.trans (Cost.trans refusal (condition x ind))
      (c.mono (add_le (refl _) (sum_mono (g:=u) (fun i _ => (spec i).2.2.1))))
    exact independent_gain (a:=a) (u:=u) hh (fun i _ => (spec i).2.1)
      (threshold laws positive commutes parameter room) (minOld _ _ terms) comparison
  have dep : ∃ p q, p < m ∧ q < m ∧ p ≠ q ∧ d (x p) (x q) ≤ u p + u q := by
    apply Classical.byContradiction
    intro no
    apply ind
    intro p q hp hq neq h
    exact no ⟨p,q,hp,hq,neq,Cost.trans h (add_le (spec p).2.2.1 (spec q).2.2.1)⟩
  have ordered : ∃ p q, p < m ∧ q < m ∧ p ≠ q ∧ d (x p) (x q) ≤ u p + u q ∧
      u q ≤ u p := by
    obtain ⟨i,j,hi,hj,ne,close⟩ := dep
    rcases laws.total (u j) (u i) with h|h
    · exact ⟨i,j,hi,hj,ne,close,h⟩
    · exact ⟨j,i,hj,hi,ne.symm,by rw [metric.sym,comm]; exact close,h⟩
  obtain ⟨p,q,hp,hq,ne,close,larger⟩ := ordered
  obtain ⟨v,hv⟩ := laws.diff (g (x q)) (f (z p))
  rw [comm] at hv
  have flatBound := tuple_flat (q:=q) laws metric after minimal hp
  have tri : d (x q) (z p) ≤ d (x p) (x q) + u p := by
    apply Cost.trans (metric.tri _ (x p) _)
    rw [metric.sym (x q) (x p)]
    exact add_le (refl _) (spec p).2.1
  have change := (dependent_replace (spec p).1 hv flatBound close larger tri).2
  let y := fun i => if i=q then z p else z i
  let delta := fun i => if i=q then v else u i
  have eq (i : Nat) (_ : i<m) : f (y i) + delta i = g (x i) := by
    by_cases t : i=q
    · subst i; simpa only [y,delta,↓reduceIte] using hv
    simpa only [y,delta,if_neg t] using (spec i).1
  have short (i : Nat) (_ : i<m) : d (x i) (y i) ≤ five (delta i) := by
    by_cases t : i=q
    · subst i; simpa only [y,delta,↓reduceIte] using change
    simpa only [y,delta,if_neg t] using near i
  obtain ⟨G,h,terms,hh,nn,comparison⟩ := compare_tuple laws metric after eq short
  have pays (i) (hi : i<m) (good : i ≠ q) : l (u i) ≤ sum h m := by
    have reg : h i + b (d (x i) (z i)) = u i := by
      simpa only [y,delta,if_neg good] using hh i hi
    have cost := (spec i).2.1
    exact Cost.trans (regular_pays laws.parameters laws.beta (Cost.trans (metric.nn _ _) cost) cost reg)
      (itemLeSum hi nn)
  exact compression_gain laws.total laws.diff metric.zero metric.nn laws.contraction laws.beta
    phase minOld terms hp hq ne (by simp [y]) (fun i _ hi => by simp [y,hi])
    comparison pays (fun i _ => (spec i).2.2.2)

end Phase
