import WalkerPaper

/-! The two routes, the exact optimum and the first decision in the opening example. -/
noncomputable section
namespace Paper.Alternating
open PairBridge Online

variable {X : Type}

/-- Alternate between the two points, requesting the second point first. -/
def requests (a b : X) : ℕ → List X
  | 0 => []
  | n + 1 => b :: requests b a n

private theorem parked (a b : X) (p : Pair X) (ha : serves a p) (hb : serves b p)
    (n : ℕ) : List.Forall₂ serves (requests a b n) (List.replicate n p) := by
  induction n generalizing a b with
  | zero => exact .nil
  | succ n ih => exact .cons hb (ih b a hb ha)

variable [MetricSpace X]

private theorem shuttle (a b z : X) (hab : dist a b = 1) (W : ℝ) (n : ℕ) :
    let rs := requests a b n
    let cs := rs.map (fun r => tuple r z)
    rs.length = n ∧ List.Forall₂ serves rs cs ∧
      walk (weighted (tuple 1 W) dist) (tuple a z) cs = n := by
  induction n generalizing a b with
  | zero => exact ⟨rfl, .nil, by simp [requests, walk]⟩
  | succ n ih =>
    obtain ⟨l,s,c⟩ := ih b a ((dist_comm b a).trans hab)
    refine ⟨congrArg Nat.succ l, .cons ⟨false,rfl⟩ s, ?_⟩
    simp [requests, walk, c, weighted, Fintype.sum_bool, tuple, hab, add_comm]

private theorem move_price (W : ℝ) (x y : Pair X) :
    weighted (tuple 1 W) dist x y =
      dist (x false) (y false) + W * dist (x true) (y true) := by
  simp [weighted, Fintype.sum_bool, tuple, add_comm]

private theorem metric_laws {W : ℝ} (hW : 1 < W) :
    Phase.DistLaws (weighted (tuple 1 W) (dist : X → X → ℝ)) := by
  have base : Phase.DistLaws (dist : X → X → ℝ) :=
    ⟨fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩
  apply weighted_laws base
  intro i
  cases i
  · exact zero_le_one
  · exact zero_le_one.trans hW.le

private theorem static_price (W : ℝ) (x p : Pair X) (n : ℕ) :
    walk (weighted (tuple 1 W) dist) x (List.replicate (n+1) p) =
      weighted (tuple 1 W) dist x p := by
  have rest : walk (weighted (tuple 1 W) dist) p (List.replicate n p) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, walk, ih, move_price]
  rw [List.replicate_succ, walk, rest, add_zero]

/-- The light can shuttle from a, or the heavy can move from c to b once. -/
theorem two_routes (a b c : X) (hab : dist a b = 1) (_hac : dist a c = 1)
    (hbc : dist b c = 1) (W : ℝ) (_hW : 1 < W) (n : ℕ) :
    let rs := requests a b (n+1)
    let light := rs.map (fun r => tuple r c)
    let heavy := List.replicate (n+1) (tuple a b)
    let d := weighted (tuple 1 W) (dist : X → X → ℝ)
    rs.length = n+1 ∧ List.Forall₂ serves rs light ∧ walk d (tuple a c) light = (n : ℝ)+1 ∧
      List.Forall₂ serves rs heavy ∧ walk d (tuple a c) heavy = W := by
  obtain ⟨l,s,cost⟩ := shuttle a b c hab W (n+1)
  refine ⟨l,s,by simpa using cost,parked a b _ ⟨false,rfl⟩ ⟨true,rfl⟩ (n+1),?_⟩
  simp [static_price, move_price, tuple, dist_comm c b, hbc]

/-- With both servers initially at a, park the light at b on the first request.
The heavy remains at a, so no later request incurs any cost. -/
theorem colocated_opt (a b : X) (hab : dist a b = 1) (W : ℝ) (hW : 1 < W) (n : ℕ) :
    Phase.Opt (weighted (tuple 1 W) dist) (tuple a a)
      ((requests a b (n+1)).map serves) 1 := by
  have law := metric_laws (X := X) hW
  apply (opt_iff_route law).mpr
  constructor
  · refine ⟨List.replicate (n+1) (tuple b a),
      parked a b _ ⟨true,rfl⟩ ⟨false,rfl⟩ (n+1), ?_⟩
    simp [static_price, move_price, tuple, hab]
  · intro cs legal
    rw [requests] at legal
    obtain ⟨p,ps,⟨i,hi⟩,_,rfl⟩ := List.forall₂_cons_left_iff.mp legal
    rw [walk]
    apply le_add_of_le_of_nonneg _ (walk_nonneg law p ps)
    rw [move_price]
    cases i with
    | false =>
      rw [hi]
      exact le_add_of_le_of_nonneg hab.ge (mul_nonneg (zero_le_one.trans hW.le) dist_nonneg)
    | true =>
      rw [hi]
      apply le_add_of_nonneg_of_le dist_nonneg
      simpa [tuple, hab] using hW.le

/-- Either the light follows the entire word, or the cost includes at least
the distance charged to the heavy for reaching one of the requested points. -/
private theorem route_lower (W : ℝ) (hW : 1 < W) (n : ℕ)
    (a b : X) (hab : dist a b = 1) (o : Pair X) (ho : o false = a)
    (cs : List (Pair X)) (legal : List.Forall₂ serves (requests a b n) cs) :
    let t := walk (weighted (tuple 1 W) dist) o cs
    (n : ℝ) ≤ t ∨ W * dist (o true) a ≤ t ∨ W * dist (o true) b ≤ t := by
  have law := metric_laws (X := X) hW
  have pos : 0 ≤ W := zero_le_one.trans hW.le
  induction n generalizing a b o cs with
  | zero =>
    left
    simpa using walk_nonneg law o cs
  | succ n ih =>
    rw [requests] at legal
    obtain ⟨p,ps,⟨i,hi⟩,tail,rfl⟩ := List.forall₂_cons_left_iff.mp legal
    dsimp only
    rw [walk, move_price]
    have via (z : X) (charge : W * dist (p true) z ≤ walk (weighted (tuple 1 W) dist) p ps) :
        W * dist (o true) z ≤ dist (o false) (p false) + W * dist (o true) (p true) +
          walk (weighted (tuple 1 W) dist) p ps := by
      have tri := mul_le_mul_of_nonneg_left (dist_triangle (o true) (p true) z) pos
      rw [mul_add] at tri
      exact tri.trans (add_le_add (le_add_of_nonneg_left dist_nonneg) charge)
    cases i with
    | true =>
      right
      right
      rw [hi]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left dist_nonneg) (walk_nonneg law p ps)
    | false =>
      rcases ih b a ((dist_comm b a).trans hab) p hi ps tail with paid | paid | paid
      · left
        rw [ho, hi, hab, Nat.cast_succ, add_comm (n : ℝ)]
        exact add_le_add (le_add_of_nonneg_right (mul_nonneg pos dist_nonneg)) paid
      · exact Or.inr (Or.inr (via b paid))
      · exact Or.inr (Or.inl (via a paid))

/-- With the light at a and the heavy at a third point c, the better of
shuttling and parking the heavy at b is optimal for every nonempty word. -/
theorem alternating_opt (a b c : X) (hab : dist a b = 1) (hac : dist a c = 1)
    (hbc : dist b c = 1) (W : ℝ) (hW : 1 < W) (n : ℕ) :
    Phase.Opt (weighted (tuple 1 W) dist) (tuple a c)
      ((requests a b (n+1)).map serves) (min ((n : ℝ) + 1) W) := by
  apply (opt_iff_route (metric_laws (X := X) hW)).mpr
  constructor
  · obtain ⟨_,sl,pl,sh,ph⟩ := two_routes a b c hab hac hbc W hW n
    rcases le_total ((n : ℝ) + 1) W with h | h
    · exact ⟨_,sl,pl.trans (min_eq_left h).symm⟩
    · exact ⟨_,sh,ph.trans (min_eq_right h).symm⟩
  · intro cs legal
    have low := route_lower W hW (n+1) a b hab (tuple a c) rfl cs legal
    simp only [Nat.cast_succ, tuple, dist_comm c a, dist_comm c b, hac, hbc,
      mul_one, or_self] at low
    exact low.elim (fun h => (min_le_left _ _).trans h) (fun h => (min_le_right _ _).trans h)

/-- No first move is optimal for both a single request and a word longer than W.
Any route costing at most W on the longer word spends more than one immediately. -/
theorem no_common_first_move (a b c : X) (hab : dist a b = 1) (hac : dist a c = 1)
    (hbc : dist b c = 1) (W : ℝ) (hW : 1 < W) (n : ℕ) (long : W < (n : ℝ) + 1)
    (p : Pair X) (ps : List (Pair X))
    (legal : List.Forall₂ serves (requests a b (n+1)) (p :: ps))
    (budget : walk (weighted (tuple 1 W) dist) (tuple a c) (p :: ps) ≤ W) :
    1 < weighted (tuple 1 W) dist (tuple a c) p := by
  rw [requests] at legal
  cases legal with
  | cons served tail =>
    obtain ⟨i,hi⟩ := served
    rw [move_price]
    cases i with
    | true =>
      rw [hi]
      simp only [tuple, dist_comm c b, hbc, mul_one]
      exact hW.trans_le (le_add_of_nonneg_left dist_nonneg)
    | false =>
      exfalso
      rw [walk, move_price, hi] at budget
      simp only [tuple, hab] at budget
      have pos : 0 ≤ W := zero_le_one.trans hW.le
      have via (z : X) (hz : dist z c = 1)
          (pay : W * dist (p true) z ≤ walk (weighted (tuple 1 W) dist) p ps) : False := by
        have bound := mul_le_mul_of_nonneg_left (dist_triangle c (p true) z) pos
        rw [dist_comm c z, hz, mul_one, mul_add] at bound
        linarith only [budget, pay, bound]
      rcases route_lower W hW n b a ((dist_comm b a).trans hab) p hi ps tail with h | h | h
      · have nn : 0 ≤ W * dist c (p true) := mul_nonneg pos dist_nonneg
        linarith only [budget, h, long, nn]
      · exact via b hbc h
      · exact via a hac h

end Paper.Alternating
