import Std

namespace Phase

class Cost (C : Type) extends Add C, LE C, Zero C where
  assoc : ∀ x y z : C, x + y + z = x + (y + z)
  comm : ∀ x y : C, x + y = y + x
  zero_add : ∀ x : C, 0 + x = x
  refl : ∀ x : C, x ≤ x
  trans : ∀ {x y z : C}, x ≤ y → y ≤ z → x ≤ z
  add_le : ∀ {x y z t : C}, x ≤ y → z ≤ t → x + z ≤ y + t
  cancel : ∀ {x y z : C}, x + z ≤ y + z → x ≤ y

variable {C : Type} [Cost C]

instance : Std.Associative (α := C) (· + ·) := ⟨Cost.assoc⟩
instance : Std.Commutative (α := C) (· + ·) := ⟨Cost.comm⟩
instance : Trans (α := C) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Cost.trans⟩

open Cost

/-- A monotone additive scaling of signed costs. -/
structure Scale (C : Type) [Cost C] where
  run : C → C
  zero : run 0 = 0
  add : ∀ x y, run (x + y) = run x + run y
  mono : ∀ {x y}, x ≤ y → run x ≤ run y

instance : CoeFun (Scale C) (fun _ => C → C) := ⟨Scale.run⟩

def Scale.iter (a : Scale C) : Nat → C → C
  | 0 => id
  | n+1 => fun x => a.iter n (a x)

theorem Scale.iter_add (a : Scale C) (n : Nat) (x y : C) :
    a.iter n (x + y) = a.iter n x + a.iter n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [iter, a.add, ih]

theorem Scale.iter_mono (a : Scale C) {x y : C} (h : x ≤ y) (n : Nat) :
    a.iter n x ≤ a.iter n y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (a.mono h)

theorem nn_add {x y : C} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  simpa only [zero_add] using add_le hx hy

theorem le_of_add_nn (x : C) {y : C} (hy : 0 ≤ y) : x ≤ x + y := by
  simpa only [comm x (0:C), zero_add] using add_le (refl x) hy

theorem Scale.nn (a : Scale C) {x : C} (h : 0 ≤ x) : 0 ≤ a x := by
  simpa only [a.zero] using a.mono h

def five (x : C) : C := x + x + (x + x) + x

def sum (f : Nat → C) : Nat → C
  | 0 => 0
  | n+1 => sum f n + f n

theorem sumNN {f : Nat → C} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sum f n := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact nn_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem itemLeSum {f : Nat → C} {k n : Nat} (hk : k < n)
    (h : ∀ i, i < n → 0 ≤ f i) : f k ≤ sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k = n
    · subst k
      rw [sum, comm]
      exact le_of_add_nn _ (sumNN fun i hi => h i (by omega))
    · exact Cost.trans (ih (by omega) (fun i hi => h i (by omega)))
        (le_of_add_nn _ (h n (by omega)))

/-- The sequence of potential terms, with coefficient α^i (zero-based). -/
def potential (a : Scale C) (G : Nat → C) := sum (fun i => a.iter i (G i))

/-- The geometric induction. If each changed term is at least h_i minus
the accumulated v's, and h_i ≥ α(h_i+v_i), then the potential increases
by at least α^(r−1) times the sum of h_i. -/
theorem accumulate {a : Scale C} {h v G J : Nat → C} {r : Nat}
    (localStep : ∀ i, i < r → G i + h i ≤ J i + sum v i)
    (balance : ∀ i, i < r → a (h i + v i) ≤ h i) :
    potential a G r + a.iter (r-1) (sum h r) ≤ potential a J r := by
  have total (n : Nat) (hn : n ≤ r) : a (sum h n + sum v n) ≤ sum h n := by
    induction n with
    | zero => simp only [sum, zero_add, a.zero]; exact refl _
    | succ n ih =>
      simp only [sum]
      rw [show sum h n + h n + (sum v n + v n) =
          sum h n + sum v n + (h n + v n) by ac_rfl, a.add]
      exact add_le (ih (by omega)) (balance n (by omega))
  induction r with
  | zero => simp only [potential, sum, Scale.iter, id_eq, zero_add]; exact refl _
  | succ r ih =>
    have first : potential a G r + a.iter r (sum h r + sum v r) ≤ potential a J r := by
      cases r with
      | zero => simp only [potential, sum, Scale.iter, id_eq, zero_add]; exact refl _
      | succ n =>
        exact Cost.trans (add_le (refl _) (a.iter_mono (total (n+1) (by omega)) n))
          (ih (fun i h' => localStep i (by omega)) (fun i h' => balance i (by omega))
            (fun j hj => total j (by omega)))
    have second := a.iter_mono (localStep r (by omega)) r
    rw [Scale.iter_add] at first
    rw [Scale.iter_add, Scale.iter_add] at second
    unfold potential
    simp only [sum,Nat.add_sub_cancel,Scale.iter_add]
    apply cancel (z := a.iter r (sum v r))
    unfold potential at first
    calc
      _ = (sum (fun i => a.iter i (G i)) r + (a.iter r (sum h r) + a.iter r (sum v r))) +
          (a.iter r (G r) + a.iter r (h r)) := by ac_rfl
      _ ≤ _ := add_le first second
      _ = _ := by ac_rfl

/-- Exactly the minimization defining each potential term, encoded by a
witness attaining the minimum and the inequalities for all old indices.
The representation G_i + minimum = work_i allows signed G_i. -/
def IsTerm (b : Scale C) (f : Nat → C) (D : Nat → Nat → C) (G : Nat → C) (i : Nat) : Prop :=
  if i = 0 then G i = f i else
    (∃ j, j < i ∧ G i + (f j + b (D j i)) = f i) ∧
    (∀ j, j < i → f i ≤ G i + (f j + b (D j i)))

/-- The complete comparison inequality (eq. phasecomp), for signed ordered
additive costs. Here f,g are work values on two tuples, D,E their internal
distances, d the distances between corresponding entries, a,b the α,β
multipliers. Delta and h are given by defining equations. -/
theorem compare {a b : Scale C} {f g d h delta G J : Nat → C} {D E : Nat → Nat → C}
    {r : Nat}
    (parameters : ∀ x, a (x + x) + b (five x) = x)
    (before : ∀ i, i < r → IsTerm b f D G i)
    (after : ∀ i, i < r → IsTerm b g E J i)
    (triangle : ∀ i, i < r → ∀ j, j < i → E j i ≤ D j i + d j + d i)
    (dd : ∀ i, i < r → f i + delta i = g i)
    (hh : ∀ i, i < r → h i + b (d i) = delta i)
    (dn : ∀ i, i < r → 0 ≤ d i)
    (nonneg : ∀ i, i < r → 0 ≤ delta i)
    (short : ∀ i, i < r → d i ≤ five (delta i)) :
    potential a G r + a.iter (r-1) (sum h r) ≤ potential a J r := by
  let v := fun i => delta i + b (d i)
  have vnn (i) (hi : i < r) : 0 ≤ v i := nn_add (nonneg i hi) (b.nn (dn i hi))
  apply accumulate (v := v)
  · intro i hi
    have pre := before i hi
    have post := after i hi
    by_cases e : i = 0
    · simp only [IsTerm, e, if_true] at pre post
      subst i
      rw [pre, post, sum, comm (g 0), zero_add, ← dd 0 hi, ← hh 0 hi]
      exact add_le (refl _) (le_of_add_nn _ (b.nn (dn 0 hi)))
    · simp only [IsTerm, if_neg e] at pre post
      obtain ⟨j,hj,hmin⟩ := pre.1
      have hjr : j < r := by omega
      have bound := b.mono (triangle i hi j hj)
      rw [b.add, b.add] at bound
      have bigger := add_le (refl (J i)) (add_le (refl (g j)) bound)
      have hsum := itemLeSum (f := v) hj (fun k hk => vnn k (by omega))
      apply cancel (z := f j + b (D j i) + b (d i))
      calc
        _ = G i + (f j + b (D j i)) + (h i + b (d i)) := by ac_rfl
        _ = g i := by rw [hmin, hh i hi, dd i hi]
        _ ≤ J i + (g j + b (E j i)) := post.2 j hj
        _ ≤ _ := bigger
        _ = J i + v j + (f j + b (D j i) + b (d i)) := by
          rw [← dd j hjr]; unfold v; ac_rfl
        _ ≤ _ := add_le (add_le (refl _) hsum) (refl _)
  · intro i hi
    have decomp : h i + v i = delta i + delta i := by
      unfold v
      rw [← hh i hi]; ac_rfl
    rw [decomp]
    apply cancel (z := b (d i))
    calc
      _ ≤ a (delta i + delta i) + b (five (delta i)) := add_le (refl _) (b.mono (short i hi))
      _ = _ := (parameters _).trans (hh i hi).symm

theorem sum_mono {f g : Nat → C} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact add_le (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sum_add (f g : Nat → C) (n : Nat) : sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => exact (zero_add _).symm
  | succ n ih =>
    simp only [sum, ih]
    ac_rfl

theorem zeros (r : Nat) : sum (fun _ => (0 : C)) r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sum, ih, zero_add]

theorem exchange (z : Nat → Nat → C) (N r : Nat) :
    sum (fun i => sum (z i) N) r = sum (fun j => sum (fun i => z i j) r) N := by
  induction r with
  | zero => exact (zeros N).symm
  | succ r ih =>
    simp only [sum, ih, sum_add]

theorem indicator_sum (p : C) (a N : Nat) :
    sum (fun j => if a = j then p else 0) N = if a < N then p else 0 := by
  induction N with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih]
    by_cases he : a = n
    · subst a; simp only [Nat.lt_irrefl, ↓reduceIte, zero_add, Nat.lt_succ_self]
    · rw [if_neg he, comm, zero_add]
      split <;> split <;> first | rfl | omega

def twice (x : C) := x + x

theorem twice_mono {x y : C} (h : x ≤ y) : twice x ≤ twice y := add_le h h

/-- Charging one candidate over its increasing scales. Repeated uses need not
be consecutive, and we permit arbitrary interleaving with other candidates. -/
theorem geometric {r k : Nat} {p L : Nat → C} {candidate : Nat → Nat} {B : C}
    (nn : 0 ≤ B)
    (nnL : ∀ i, i < r → 0 ≤ L i)
    (limit : ∀ i, i < r → candidate i = k → twice (L i) ≤ B)
    (grow : ∀ i j, i < j → j < r → candidate i = candidate j → twice (L i) ≤ L j)
    (charge : ∀ i, i < r → p i ≤ twice (L i)) :
    sum (fun i => if candidate i = k then p i else 0) r ≤ twice B := by
  induction r generalizing B with
  | zero => exact nn_add nn nn
  | succ r ih =>
    rw [sum]
    by_cases hk : candidate r = k
    · rw [if_pos hk]
      have aux := ih (nnL r (by omega)) (fun i hi => nnL i (by omega))
        (fun i hi e => grow i r hi (by omega) (e.trans hk.symm))
        (fun i j h hj => grow i j h (by omega)) (fun i hi => charge i (by omega))
      exact Cost.trans (add_le aux (charge r (by omega))) (twice_mono (limit r (by omega) hk))
    · rw [if_neg hk, comm, zero_add]
      exact ih nn (fun i hi => nnL i (by omega)) (fun i hi => limit i (by omega))
        (fun i j h hj => grow i j h (by omega)) (fun i hi => charge i (by omega))

/-- Combiner bound for the positive-scale runs on a prefix. At the end of a
run use the chosen candidate's cumulative cost; p_i includes the return via
the origin. A candidate discarded for another at the same scale can never
qualify again there.  We permit a run boundary at every change of scale, even
if the chosen candidate stays the same. The geometric bound 8Nc* is uniform
in the number of runs, the costs, and the dyadic exponents. -/
theorem combiner {r N : Nat} {star : C} {p L : Nat → C} {candidate : Nat → Nat}
    {alive : Nat → Nat → Prop} {spent : Nat → Nat → C}
    (nn : 0 ≤ star)
    (nnL : ∀ i, i < r → 0 ≤ L i)
    (limit : ∀ i, i < r → L i ≤ twice star)
    (scale : ∀ i j, i < j → j < r → L i = L j ∨ twice (L i) ≤ L j)
    (mono : ∀ i j, i ≤ j → j < r → L i ≤ L j)
    (anti : ∀ i j, i ≤ j → j < r → L j ≤ L i → L i = L j)
    (range : ∀ i, i < r → candidate i < N)
    (survives : ∀ i, i < r → alive i (candidate i))
    (affordable : ∀ i, i < r → spent i (candidate i) ≤ L i)
    (perm : ∀ i j a, i ≤ j → j < r → alive j a → alive i a)
    (inc : ∀ i j a, i ≤ j → j < r → alive j a → spent i a ≤ spent j a)
    (drops : ∀ i, i+1 < r → L i = L (i+1) →
      ¬ (alive (i+1) (candidate i) ∧ spent (i+1) (candidate i) ≤ L (i+1)))
    (charge : ∀ i, i < r → p i ≤ twice (spent i (candidate i))) :
    sum p r ≤ sum (fun _ => twice (twice (twice star))) N := by
  have grow : ∀ i j, i < j → j < r → candidate i = candidate j → twice (L i) ≤ L j := by
    intro i j hij hj he
    rcases scale i j hij hj with eq | big
    · have same := anti i (i+1) (by omega) (by omega)
        (by rw [eq]; exact mono _ _ hij hj)
      apply False.elim
      apply drops i (by omega) same
      rw [he]
      have lives := survives j hj
      exact ⟨perm _ _ _ hij hj lives, Cost.trans (inc _ _ _ hij hj lives)
        (by rw [← same, eq]; exact affordable j hj)⟩
    · exact big
  let z := fun i j => if candidate i = j then p i else (0:C)
  have splitSum (i : Nat) (hi : i < r) : p i ≤ sum (z i) N := by
    unfold z
    rw [indicator_sum, if_pos (range i hi)]
    exact refl _
  have init := sum_mono (f := p) (g := fun i => sum (z i) N) splitSum
  rw [exchange] at init
  refine Cost.trans init (sum_mono ?_)
  intro k hk
  exact geometric (k := k) (nn_add (nn_add nn nn) (nn_add nn nn)) nnL
    (fun i hi _ => twice_mono (limit i hi)) grow
    (fun i hi => Cost.trans (charge i hi) (twice_mono (affordable i hi)))


/-- Replacing entry q by p's predecessor when the two entries are dependent.
No division is used. gp = g(x_p), gq = g(x_q), f = f(z_p), sep = d(x_p,x_q),
d = d(x_q,z_p). The two conclusions say 3u_p ≤ 5Δ_q and d ≤ 5Δ_q. -/
theorem dependent_replace {gp gq f up uq delta sep d : C}
    (wp : f + up = gp) (wq : f + delta = gq)
    (flat : five gp ≤ five gq + sep)
    (dep : sep ≤ up + uq) (larger : uq ≤ up) (tri : d ≤ sep + up) :
    up + up + up ≤ five delta ∧ d ≤ five delta := by
  have small := Cost.trans dep (add_le (refl up) larger)
  have base : up + up + up ≤ five delta := by
    apply cancel (z := five f + (up + up))
    calc
      _ = five (f + up) := by unfold five; ac_rfl
      _ = five gp := by rw [wp]
      _ ≤ five gq + sep := flat
      _ ≤ five gq + (up + up) := add_le (refl _) small
      _ = _ := by rw [← wq]; unfold five; ac_rfl
  exact ⟨base, Cost.trans (Cost.trans tri (add_le small (refl up))) base⟩

/-- G for the appended phase start is ≤ −λd, from the minimizer condition. -/
theorem append_term {G fa fz d : C} {b l : Scale C}
    (beta : ∀ x, b x = twice (l x)) (g : G + (fz + b d) = fa)
    (start : fa ≤ fz + l d) :
    G + l d ≤ 0 := by
  apply cancel (z := fz + l d)
  calc
    _ = G + (fz + b d) := by rw [beta]; unfold twice; ac_rfl
    _ = fa := g
    _ ≤ _ := by rw [zero_add]; exact start

theorem iter_zero (a : Scale C) (m : Nat) : a.iter m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ n ih => simp only [Scale.iter, a.zero, ih]

/-- After shortening the repeated tuple, one retained term pays the residual
cost. W is the old potential at the shortened tuple, T its value before
shortening, H the sum of h_i, and t the exponent m−1. -/
theorem dependent_gain {W T old new G H u d P : C} {a l : Scale C} {t : Nat}
    (shorten : W ≤ T) (oldMin : old ≤ W + a.iter t G)
    (comparison : T + a.iter t H ≤ new)
    (pays : l u ≤ H) (entry : G + l d ≤ 0) (route : P ≤ d + u) :
    old + a.iter t (l P) ≤ new := by
  have low : G + l P ≤ H := by
    calc
      _ ≤ G + l (d + u) := add_le (refl _) (l.mono route)
      _ = (G + l d) + l u := by rw [l.add, assoc]
      _ ≤ 0 + H := add_le entry pays
      _ = _ := zero_add _
  calc
    _ ≤ W + a.iter t G + a.iter t (l P) := add_le oldMin (refl _)
    _ = W + a.iter t (G + l P) := by rw [a.iter_add, assoc]
    _ ≤ T + a.iter t H := add_le shorten (a.iter_mono low t)
    _ ≤ _ := comparison

/-- Weighted-tail sign rule. T is the tail with the duplicate deleted, so
the original has tail a T. The replacement tuple has value pre because every
entry in the replaced suffix contributes zero. -/
theorem duplicate {pre G T : C} {a : Scale C}
    (sign : T ≤ 0 ∨ 0 ≤ T) (nonneg : 0 ≤ G)
    (contraction : ∀ x, x ≤ 0 → x ≤ a x) :
    pre + T ≤ pre + G + a T ∨ pre ≤ pre + G + a T := by
  rcases sign with h|h
  · exact Or.inl (add_le (le_of_add_nn _ nonneg) (contraction _ h))
  · exact Or.inr (Cost.trans (le_of_add_nn _ nonneg) (le_of_add_nn _ (a.nn h)))

theorem sum_scale (l : Scale C) (f : Nat → C) (n : Nat) :
    sum (fun i => l (f i)) n = l (sum f n) := by
  induction n with
  | zero => exact l.zero.symm
  | succ n ih => simp only [sum, l.add, ih]

/-- The strictly independent case. The refused copy gives
λP + β·Σu_i ≤ Σu_i since (1−β)(γ/c−1) = λ. -/
theorem independent_gain {a b l : Scale C} {m : Nat} {u d h : Nat → C}
    {P old T new : C}
    (costs : ∀ i, i < m → h i + b (d i) = u i)
    (proximity : ∀ i, i < m → d i ≤ u i)
    (refused : l P + b (sum u m) ≤ sum u m)
    (oldMin : old ≤ T) (comparison : T + a.iter (m-1) (sum h m) ≤ new) :
    old + a.iter (m-1) (l P) ≤ new := by
  have pays : l P ≤ sum h m := by
    apply cancel (z := b (sum d m))
    calc
      _ ≤ l P + b (sum u m) := add_le (refl _) (b.mono (sum_mono proximity))
      _ ≤ sum u m := refused
      _ ≤ _ := by
        rw [← sum_scale, ← sum_add]
        exact sum_mono (fun i hi => by rw [costs i hi]; exact refl _)
  exact Cost.trans (add_le oldMin (a.iter_mono pays _)) comparison

/-- Telescope arbitrary successive phase inequalities. -/
theorem telescope {f p q : Nat → C} {r : Nat}
    (step : ∀ i, i < r → f (i+1) + p i ≤ f i + q i) :
    f r + sum p r ≤ f 0 + sum q r := by
  induction r with
  | zero => exact refl _
  | succ n ih =>
    apply cancel (z := f n)
    simp only [sum]
    calc
      _ = (f (n+1) + p n) + (f n + sum p n) := by ac_rfl
      _ ≤ _ := add_le (step n (by omega)) (ih (fun i hi => step i (by omega)))
      _ = _ := by ac_rfl

/-- Sum of geometrically increasing budgets. -/
theorem budgets {r : Nat} {B : Nat → C} {cap : C}
    (nn : 0 ≤ cap)
    (limits : ∀ i, i < r → B i ≤ cap)
    (positive : ∀ i, i < r → 0 ≤ B i)
    (grow : ∀ i, i+1 < r → twice (B i) ≤ B (i+1)) :
    sum B r ≤ twice cap := by
  induction r generalizing cap with
  | zero => exact nn_add nn nn
  | succ n ih =>
    have prior : sum B n ≤ B n := by
      cases n with
      | zero => exact positive _ (by omega)
      | succ k =>
        have up : ∀ i, i < k+1 → B i ≤ B k := by
          intro i hi
          have chain (j : Nat) (hj : j ≤ k) (ij : i ≤ j) : B i ≤ B j := by
            induction j with
            | zero =>
              have e : i = 0 := by omega
              rw [e]; exact refl _
            | succ j sub =>
              by_cases e : i = j + 1
              · rw [e]; exact refl _
              exact Cost.trans (sub (by omega) (by omega)) (Cost.trans
                (le_of_add_nn _ (positive j (by omega))) (grow j (by omega)))
          exact chain k (by omega) (by omega)
        exact Cost.trans (ih (positive k (by omega)) up
          (fun i hi => positive i (by omega)) (fun i hi => grow i (by omega))) (grow k (by omega))
    exact Cost.trans (add_le prior (refl _)) (twice_mono (limits n (by omega)))

/-- Full doubling charge, with a and b monotone linear multipliers as in
the statement. A return is already included in p_i. -/
theorem doubling {a b : Scale C} {B p beta : Nat → C} {D benchmark : C} {r : Nat}
    (nn : 0 ≤ D)
    (limits : ∀ i, i < r → B i ≤ twice D)
    (positive : ∀ i, i < r → 0 ≤ B i)
    (grow : ∀ i, i+1 < r → twice (B i) ≤ B (i+1))
    (charges : ∀ i, i < r → p i ≤ twice (a (B i) + b (beta i)))
    (superadditive : sum beta r ≤ benchmark) :
    sum p r ≤ twice (twice (twice (a D))) + twice (b benchmark) := by
  have bound := budgets (nn_add nn nn) limits positive grow
  have less := sum_mono charges
  unfold twice at *
  simp only [sum_add, sum_scale] at less
  have budget := a.mono bound
  simp only [a.add] at budget
  have both := add_le budget (b.mono superadditive)
  calc
    _ ≤ _ := less
    _ ≤ _ := add_le both both
    _ = _ := by ac_rfl


/-- A minimizer cannot move after the last service, since λ contracts every
positive distance. costT is the work value at that service state. -/
theorem last_service {l : Scale C} {costS costT BS BT TS : C}
    (minimal : costS + l BS ≤ costT + l BT)
    (predecessor : costS = costT + TS) (tri : BT ≤ TS + BS)
    (contract : ∀ x, 0 ≤ x → x ≤ l x → x = 0) (nn : 0 ≤ TS) : TS = 0 := by
  apply contract _ nn
  apply cancel (z := costT + l BS)
  calc
    _ = costS + l BS := by rw [predecessor]; ac_rfl
    _ ≤ costT + l BT := minimal
    _ ≤ costT + l (TS + BS) := add_le (refl _) (l.mono tri)
    _ = _ := by rw [l.add]; ac_rfl

/-- Lipschitz-type condition at each new phase start S, using minimality
against a comparison state T and the triangle inequality from B. -/
theorem phase_start {l : Scale C} {costS costT BS BT ST : C}
    (minimal : costS + l BS ≤ costT + l BT) (tri : BT ≤ BS + ST) :
    costS ≤ costT + l ST := by
  apply cancel (z := l BS)
  calc
    _ ≤ costT + l BT := minimal
    _ ≤ costT + l (BS + ST) := add_le (refl _) (l.mono tri)
    _ = _ := by rw [l.add]; ac_rfl

theorem iter_reflect {a : Scale C} (reflect : ∀ x y, a x ≤ a y → x ≤ y)
    {x y : C} (n : Nat) (h : a.iter n x ≤ a.iter n y) : x ≤ y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact reflect _ _ (ih h)

theorem five_mono {x y : C} (h : x ≤ y) : five x ≤ five y := by
  exact add_le (add_le (add_le h h) (add_le h h)) h

/-- The only changed entry in a replacement has work drop delta, displacement
d, and h = delta − βd. If applying the comparison inequality to this change
does not beat the minimum, then 5 delta ≤ d. This is the flatness estimate
when the putative strict violation would allow the comparison. -/
theorem flat {a b : Scale C} {delta d h old minimum : C} {t : Nat}
    (parameters : ∀ x, a (x+x) + b (five x) = x)
    (reflect : ∀ x y, a x ≤ a y → x ≤ y)
    (nn : 0 ≤ d) (defh : h + b d = delta)
    (candidate : minimum ≤ old)
    (comparison : old + a.iter t h ≤ minimum) :
    five delta ≤ d := by
  have ih : a.iter t h ≤ a.iter t 0 := by
    rw [iter_zero]
    apply cancel (z := old)
    rw [comm, zero_add]
    exact Cost.trans comparison candidate
  have hs : delta ≤ b d := by
    rw [← defh]
    simpa only [zero_add] using add_le (iter_reflect reflect t ih) (refl (b d))
  calc
    _ ≤ five (b d) := five_mono hs
    _ = b (five d) := by simp only [five, b.add]
    _ ≤ a (d+d) + b (five d) := by
      simpa only [zero_add] using add_le (a.nn (nn_add nn nn)) (refl (b (five d)))
    _ = d := parameters _

/-- A replacement satisfying the fivefold distance condition contributes
a nonnegative h, including in the zero-distance equality case. -/
theorem short_nonnegative {a b : Scale C} {delta d h : C}
    (parameters : ∀ x, a (x+x) + b (five x) = x)
    (nn : 0 ≤ delta) (short : d ≤ five delta) (defh : h + b d = delta) :
    0 ≤ h := by
  apply cancel (z := b d)
  rw [defh]
  calc
    _ ≤ a (delta+delta) + b (five delta) := add_le (a.nn (nn_add nn nn)) (b.mono short)
    _ = _ := parameters _

/-- Each unchanged predecessor contributes h ≥ λu. -/
theorem regular_pays {a b l : Scale C} {u d h : C}
    (parameters : ∀ x, a (x+x) + b (five x) = x)
    (beta : ∀ x, b x = twice (l x))
    (nn : 0 ≤ u) (near : d ≤ u) (defh : h + b d = u) :
    l u ≤ h := by
  have single : l u ≤ b u := by rw [beta]; exact le_of_add_nn _ (l.nn nn)
  have doubled : b u + b u ≤ b (five u) := by
    rw [← b.add]
    exact b.mono (Cost.trans (le_of_add_nn _ (nn_add nn nn)) (le_of_add_nn _ nn))
  apply cancel (z := b d)
  rw [defh]
  calc
    _ ≤ b u + b u := add_le single (b.mono near)
    _ ≤ b (five u) := doubled
    _ ≤ a (u+u) + b (five u) := by
      simpa only [zero_add] using add_le (a.nn (nn_add nn nn)) (refl (b (five u)))
    _ = _ := parameters _

/-- Any map representing multiplication by a positive scalar is order
reflecting. The final phase uses that 1−2λ is positive. -/
theorem last_phase {l g c : Scale C} {D d T bound : C}
    (parameters : ∀ x, g x + c (l x) = c x + twice (l (g x)))
    (contract : ∀ x y, x + twice (l y) ≤ y + twice (l x) → x ≤ y)
    (endCondition : d ≤ D + l (D + d)) (copied : T ≤ g (D + d))
    (target : bound = twice (c D) + twice (l bound)) :
    T ≤ bound := by
  apply Cost.trans copied
  apply contract
  apply cancel (z := c (l (D+d)))
  calc
    _ = (g (D+d) + c (l (D+d))) + twice (l bound) := by ac_rfl
    _ = (c (D+d) + twice (l (g (D+d)))) + twice (l bound) := by rw [parameters]
    _ ≤ (c (D+(D+l (D+d))) + twice (l (g (D+d)))) + twice (l bound) :=
      add_le (add_le (c.mono (add_le (refl _) endCondition)) (refl _)) (refl _)
    _ = (twice (c D) + twice (l bound)) + twice (l (g (D+d))) + c (l (D+d)) := by
      rw [c.add, c.add]; unfold twice; ac_rfl
    _ = _ := by rw [← target]

/-- Telescope the two independent accounts of the refused phases. U is the
comparison budget D / (λα^(m−1)); gain multiplies by λα^(m−1).
Here t is the total number of refused phases; copy and jump exclude and
include, respectively, the work-function move. -/
theorem refused_phases {l g gain : Scale C} {t : Nat} {D U J : C}
    {phi work P copy jump : Nat → C}
    (startPhi : phi 0 = 0) (endPhi : phi t ≤ D)
    (startW : work 0 = 0) (endW : 0 ≤ work t)
    (budget : gain U = D) (jumpBound : l J = twice U + g U)
    (reflect : ∀ x y, gain x ≤ gain y → x ≤ y)
    (pos : ∀ x y, l x ≤ l y → x ≤ y)
    (growth : ∀ i, i < t → phi i + gain (P i) ≤ phi (i+1))
    (paid : ∀ i, i < t → work (i+1) + l (jump i) ≤ work i + (twice (P i) + g (P i)))
    (accepted : ∀ i, i < t → copy i ≤ g (P i)) :
    sum copy t + sum jump t ≤ g U + J := by
  have total : sum P t ≤ U := by
    have h (n : Nat) (hn : n ≤ t) : gain (sum P n) ≤ phi n := by
      induction n with
      | zero => rw [sum, startPhi, gain.zero]; exact refl _
      | succ n ih =>
        rw [sum, gain.add]
        exact Cost.trans (add_le (ih (by omega)) (refl _)) (growth n (by omega))
    apply reflect
    rw [budget]
    exact Cost.trans (h _ (by omega)) endPhi
  have copies := sum_mono accepted
  rw [sum_scale] at copies
  apply add_le (Cost.trans copies (g.mono total))
  apply pos
  rw [jumpBound]
  have charges := telescope (p := fun i => l (jump i))
    (q := fun i => twice (P i) + g (P i)) paid
  simp only [startW, zero_add, sum_scale, twice, sum_add] at charges
  have last : l (sum jump t) ≤ work t + l (sum jump t) := by
    simpa only [zero_add] using add_le endW (refl (l (sum jump t)))
  exact Cost.trans (Cost.trans last charges) (add_le (twice_mono total) (g.mono total))

end Phase
