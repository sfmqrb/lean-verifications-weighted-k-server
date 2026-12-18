import Work

/-! Strict accounting over an arbitrary phase trace. -/
namespace Phase
open Cost

variable {C S : Type} [Cost C]
variable {a b l : Scale C} {d : S → S → C} {f : S → C} {m : Nat}

def gainMap (a l : Scale C) (t : Nat) : Scale C where
  run x := a.iter t (l x)
  zero := by rw [l.zero,iter_zero]
  add x y := by rw [l.add, Scale.iter_add]
  mono h := a.iter_mono (l.mono h) t

theorem potential_nn {x : Nat → S} {G : Nat → C} (metric : DistLaws d)
    (h : Terms b f d x G m) {v : S} (same : ∀ i, x i = v) (atV : f v = 0) :
    0 ≤ potential a G m := by
  apply sumNN
  intro i hi
  have hg : 0 ≤ G i := by
    by_cases he : i = 0
    · have lhs := h i hi
      simp only [IsTerm, if_pos he, same, atV] at lhs
      rw [lhs]; exact refl _
    · exact term_nonneg h metric.zero (by omega : 0 < i) hi ((same 0).trans (same _).symm)
  have aux := a.iter_mono hg i
  rw [iter_zero] at aux
  exact aux

theorem initial_lower (laws : Laws a b l) (metric : DistLaws d)
    (O : S) (initial : ∀ x, f x = d O x)
    {x : Nat → S} {G : Nat → C} (terms : Terms b f d x G m) :
    0 ≤ potential a G m := by
  have zero : f O = 0 := (initial O).trans (metric.zero O)
  have eq (i : Nat) (_ : i < m) : f O + d O (x i) = f (x i) := by
    rw [zero,zero_add,initial]
  obtain ⟨J,h,orig,_,nn,comp⟩ := compare_tuple (y := fun _ => O) (delta:=fun i => d O (x i))
    laws metric terms eq (fun i _ => by rw [metric.sym]; exact five_large (metric.nn _ _))
  have nnJ : 0 ≤ potential a J m := potential_nn metric orig (fun _ => rfl) zero
  have nnh := a.iter_mono (sumNN nn) (m-1)
  rw [iter_zero] at nnh
  exact Cost.trans (nn_add nnJ nnh) comp

theorem constant_upper {x : S} (metric : DistLaws d) (b : Scale C)
    (hm : 1 ≤ m) :
    ∃ G, Terms b f d (fun _ => x) G m ∧ potential a G m = f x := by
  let G := fun i : Nat => if i=0 then f x else 0
  refine ⟨G,?_,?_⟩
  · intro i _
    by_cases hi : i=0
    · simp only [G,IsTerm,if_pos hi]
    simp only [G,IsTerm,if_neg hi,metric.zero,b.zero,comm (f x) (0:C),zero_add]
    exact ⟨⟨0,by omega,trivial⟩,fun _ _ => refl _⟩
  · induction m with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k
        simp only [potential,sum,G,↓reduceIte,Scale.iter,id_eq,zero_add]
      rw [pot_succ, ih (by omega), show G k = 0 by simp [G,h], iter_zero, comm,zero_add]


/-- A complete phase trace, including the final possibly empty phase.
The actual copy's cost on a refused phase is 'actual'; only 'copied' is
paid before going from 'before' to the next start. 'D' is the global
optimum, 'e' a terminal optimum state, and 'last' the cost of the final
non-refused block. The inequality 'back' charges a phase optimum, the
return to its start and a move to the pre-jump position. The three scalar
bounds U, J, R express respectively D/(λα^(m−1)), (2+γ)U/λ and
2cD/(1−2λ). The final result γU + J + R is the exact unrounded bound.
All scalar identities, existence of optimal path splits and the operational
conditions of the online execution are premises, not Lean constructions
of an online algorithm. -/
theorem trace_bound (laws : Laws a b l) (metric : DistLaws d)
    (antisymm : ∀ x y : C, x ≤ y → y ≤ x → x = y)
    (hm : 2 ≤ m)
    {n : Nat} {start before : Nat → S} {O e : S}
    {w f : Nat → S → C} {c gamma : Scale C} {P actual copied : Nat → C}
    {D last U J R : C}
    (positive : ∀ v u, c v ≤ c u → v ≤ u)
    (commutes : ∀ v, b (c v) = c (b v))
    (parameter : ∀ v, gamma v + c (l v) = c v + b (gamma v))
    (pos : ∀ x y, l x ≤ l y → x ≤ y)
    (contract : ∀ x y, x + twice (l y) ≤ y + twice (l x) → x ≤ y)
    (budget : a.iter (m-1) (l U) = D)
    (jumpBound : l J = twice U + gamma U)
    (target : R = twice (c D) + twice (l R))
    (first : start 0 = O)
    (initial : ∀ x, f 0 x = d O x)
    (endpos : d O (start n) ≤ f n (start n))
    (endOpt : f n e ≤ D)
    (endDist : d O e ≤ D)
    (tail : last ≤ gamma (D + d O (start n)))
    (supports : ∀ i, i ≤ n → ∃ s k, Supports (f i) d s k)
    (decompose : ∀ i, i < n → ∀ s, ∃ z u, f i z + u = f (i+1) s ∧
      d s z ≤ u ∧ w i s ≤ u ∧ P i ≤ d z (start i) + u)
    (refusal : ∀ i, i < n → gamma (P i) ≤ actual i)
    (condition : ∀ i, i < n → ∀ v, Independent d (w i) v m →
      actual i ≤ c (P i + sum (fun j => w i (v j)) m))
    (accepted : ∀ i, i < n → copied i ≤ gamma (P i))
    (jumpMin : ∀ i, i < n → ∀ x,
      f (i+1) (start (i+1)) + l (d (before i) (start (i+1))) ≤
        f (i+1) x + l (d (before i) x))
    (back : ∀ i, i < n → f (i+1) (before i) ≤ f i (start i) + (twice (P i) + copied i)) :
    sum copied n + sum (fun i => d (before i) (start (i+1))) n + last ≤ gamma U + J + R := by
  have origin : f 0 (start 0) = 0 := by rw [initial,first,metric.zero]
  have beginPhase (i : Nat) (hi : i ≤ n) (z : S) :
      f i (start i) ≤ f i z + l (d z (start i)) := by
    cases i with
    | zero =>
      rw [origin,initial]
      exact nn_add (metric.nn _ _) (l.nn (metric.nn _ _))
    | succ k =>
      rw [metric.sym]
      exact phase_start (jumpMin k hi z) (metric.tri _ _ _)
  have fin : d O (start n) ≤ D + l (D + d O (start n)) := by
    have tri := metric.tri e O (start n)
    rw [metric.sym e O] at tri
    have aux := Cost.trans tri (add_le endDist (refl _))
    exact Cost.trans endpos (Cost.trans (beginPhase n (Nat.le_refl _) e)
      (add_le endOpt (l.mono aux)))
  apply add_le _ (last_phase (fun x => by rw [parameter,laws.beta]) contract fin tail target)
  have mins (i : Nat) : ∃ x G, Terms b (f (min i n)) d x G m ∧ ∀ y K, Terms b (f (min i n)) d y K m →
      potential a G m ≤ potential a K m := by
    obtain ⟨_,_,support⟩ := supports (min i n) (Nat.min_le_right _ _)
    exact potential_minimizer laws.total laws.diff metric.tri metric.sym metric.nn
      laws.parameters support m
  let x := fun i => Classical.choose (mins i)
  let G := fun i => Classical.choose (Classical.choose_spec (mins i))
  have good (i) (hi : i ≤ n) : Terms b (f i) d (x i) (G i) m ∧ ∀ y K, Terms b (f i) d y K m →
      potential a (G i) m ≤ potential a K m :=
    by
      have h : Terms b (f (min i n)) d (x i) (G i) m ∧ ∀ y K, Terms b (f (min i n)) d y K m →
          potential a (G i) m ≤ potential a K m := Classical.choose_spec (Classical.choose_spec (mins i))
      rw [Nat.min_eq_left hi] at h
      exact h
  let phi := fun i => potential a (G i) m
  have upper (i) (hi : i ≤ n) (v : S) : phi i ≤ f i v := by
    obtain ⟨K,hK,atV⟩ := constant_upper (a:=a) (x:=v) (f:=f i) metric b (by omega : 1 ≤ m)
    exact Cost.trans ((good i hi).2 _ _ hK) (by rw [atV]; exact refl _)
  have zeroPhi : phi 0 = 0 :=
    antisymm _ _ (Cost.trans (upper 0 (by omega) (start 0)) (by rw [origin]; exact refl _))
      (initial_lower laws metric O initial (good 0 (by omega)).1)
  have growth (i) (hi : i < n) : phi i + (gainMap a l (m-1)) (P i) ≤ phi (i+1) :=
    refusal_gain laws metric positive commutes parameter (beginPhase i (by omega))
      (good i (by omega)).2 (good (i+1) hi).1 (good (i+1) hi).2 (decompose i hi) (refusal i hi) (condition i hi)
  have paid (i) (hi : i < n) :
      f (i+1) (start (i+1)) + l (d (before i) (start (i+1))) ≤
        f i (start i) + (twice (P i) + gamma (P i)) := by
    have h := jumpMin i hi (before i)
    rw [metric.zero, l.zero, comm _ 0, zero_add] at h
    exact Cost.trans h (Cost.trans (back i hi)
      (add_le (refl _) (add_le (refl _) (accepted i hi))))
  exact refused_phases (work:=fun i => f i (start i))
    (gain:=gainMap a l (m-1))
    (jump:=fun i => d (before i) (start (i+1)))
    zeroPhi (Cost.trans (upper n (by omega) e) endOpt) origin (Cost.trans (metric.nn _ _) endpos)
    budget jumpBound (fun _ _ h => pos _ _ (iter_reflect laws.reflect (m-1) h))
    pos growth paid accepted


/-- Competitive bound for a trace of n refused phases then one ordinary
phase. A trace contains the actual prefix work functions and per-phase
optimal and free work values, assumed attained, plus the algorithm's
threshold decisions. A copy's accepted moves reach 'before' at cost
'copied'; the proposed but refused move is charged only in 'actual'.
The work-function jumps obey their minimizing rule. The output excludes
any additive constant. This theorem proves the accounting of all traces
meeting these premises, not the construction of those traces from an
executable deterministic strategy. -/
theorem strict_trace (laws : Laws a b l) (metric : DistLaws d)
    (anti : ∀ x y : C, x ≤ y → y ≤ x → x = y)
    (hm : 2 ≤ m)
    {n : Nat} {start before : Nat → S} {O : S}
    {w f : Nat → S → C} {c gamma : Scale C} {P actual copied : Nat → C}
    {D U J R : C} {pref block : Nat → List (S → Prop)}
    (positive : ∀ v u, c v ≤ c u → v ≤ u)
    (commutes : ∀ v, b (c v) = c (b v))
    (parameter : ∀ v, gamma v + c (l v) = c v + b (gamma v))
    (pos : ∀ x y, l x ≤ l y → x ≤ y)
    (contract : ∀ x y, x + twice (l y) ≤ y + twice (l x) → x ≤ y)
    (budget : a.iter (m-1) (l U) = D)
    (jumpBound : l J = twice U + gamma U)
    (target : R = twice (c D) + twice (l R))
    (first : start 0 = O)
    (empty : pref 0 = [])
    (concat : ∀ i, i < n → pref (i+1) = pref i ++ block i)
    (whole : Opt d O (pref n ++ block n) D)
    (work : ∀ i, i ≤ n → Work d O (pref i) (f i))
    (free : ∀ i, i < n → FreeWork d (block i) (w i))
    (optimal : ∀ i, i ≤ n → Opt d (start i) (block i) (P i))
    (supports : ∀ i, i ≤ n → ∃ s k, Supports (f i) d s k)
    (refusal : ∀ i, i < n → gamma (P i) ≤ actual i)
    (condition : ∀ i, i < n → ∀ v, Independent d (w i) v m →
      actual i ≤ c (P i + sum (fun j => w i (v j)) m))
    (accepted : ∀ i, i ≤ n → copied i ≤ gamma (P i))
    (movement : ∀ i, i < n → d (start i) (before i) ≤ copied i)
    (jumpMin : ∀ i, i < n → ∀ x,
      f (i+1) (start (i+1)) + l (d (before i) (start (i+1))) ≤
        f (i+1) x + l (d (before i) x)) :
    sum copied n + sum (fun i => d (before i) (start (i+1))) n + copied n ≤ gamma U + J + R := by
  have initial (x) : f 0 x = d O x := by
    obtain ⟨p,min⟩ := work 0 (by omega) x
    apply anti
    · rw [empty] at min
      have one := min _ (.move (.idle x))
      rw [comm _ 0,zero_add] at one
      exact one
    · exact p.direct metric
  have ext (i : Nat) (hi : i<n) : Work d O (pref i ++ block i) (f (i+1)) := by
    rw [← concat i hi]
    exact work _ hi
  obtain ⟨e,path⟩ := whole.1
  obtain ⟨y,p,q,hp,hq,eq⟩ := path.split_aux (pref n) (block n) rfl
  have endOpt : f n e ≤ D := by
    have cand := hp.join (Path.move (x:=y) (.idle e))
    rw [List.append_nil,comm (d y e) 0,zero_add] at cand
    rw [←eq]
    exact Cost.trans ((work n (by omega) e).2 _ cand) (add_le (refl _) (hq.direct metric))
  have terminal := Cost.trans (accepted n (by omega))
    (gamma.mono (last_cost metric whole (optimal n (by omega))))
  refine trace_bound laws metric anti hm positive commutes parameter pos contract
    budget jumpBound target first initial ((work n (by omega) _).1.direct metric)
    endOpt (path.direct metric) terminal supports ?_ refusal condition
    (fun i hi => accepted i (by omega)) jumpMin ?_
  · intro i hi
    exact splitPath metric anti (work i (by omega)) (ext i hi) (free i hi) (optimal i (by omega))
  · intro i hi
    have bound := detour metric (work i (by omega)) (ext i hi) (optimal i (by omega)) (before i)
    rw [← assoc (P i) (P i)] at bound
    exact Cost.trans bound (add_le (refl _) (add_le (refl _) (movement i hi)))

end Phase
