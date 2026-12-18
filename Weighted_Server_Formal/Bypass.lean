import Std

/-!
Kernel-checked lemmas for "Two coordinates and the bypass bit".  The cost
structure is abstract: every proof uses only order, addition and, for paths,
the triangle inequality. It therefore covers arbitrary nonnegative real costs,
without a discretisation argument. Transform.lean proves the work-function
transformation. BypassOnline.lean and Star.lean give the online algorithm.
-/
namespace Bypass

/-- The two labels of any pair of solutions cannot agree in a separating slot.
Only the times marked by 'active' matter: in the bypass proof we remove the
A-requests in marked gaps and all resets. -/
def Avoid {T : Type} (active : T → Prop) (a b : T → Bool) (i : Bool) :=
  ∀ t, active t → ¬ (a t = i ∧ b t = i)

def Both {T : Type} (a : T → Bool) (j : Bool) (s t : T) :=
  a s = j ∧ a t = j

def Together {T : Type} (active : T → Prop) (a b c : T → Bool) :=
  ∃ j, ∀ s t, active s → active t → Both a j s t ∨ Both b j s t ∨ Both c j s t

set_option synthInstance.maxSize 4096 in
private theorem twoOfThree (i a b c x y z : Bool)
    (h₁ : ¬(a=i ∧ b=i)) (h₂ : ¬(a=i ∧ c=i)) (h₃ : ¬(b=i ∧ c=i))
    (h₄ : ¬(x=i ∧ y=i)) (h₅ : ¬(x=i ∧ z=i)) (h₆ : ¬(y=i ∧ z=i)) :
    (a = !i ∧ x = !i) ∨ (b = !i ∧ y = !i) ∨ (c = !i ∧ z = !i) := by
  decide +revert

private theorem commonCentre {T : Type} {active : T → Prop} {a b c : T → Bool}
    {i k : Bool} (hab : Avoid active a b i) (hac : Avoid active a c i)
    (hbc : Avoid active b c k) : Together active a b c := by
  refine ⟨!i, fun s t hs ht => ?_⟩
  by_cases h : k = i
  · subst k
    exact twoOfThree i (a s) (b s) (c s) (a t) (b t) (c t)
      (hab s hs) (hac s hs) (hbc s hs) (hab t ht) (hac t ht) (hbc t ht)
  · have always : ∀ u, active u → a u = !i := by
      intro u hu
      have step : ∀ i k x y z : Bool, k ≠ i → ¬(x=i ∧ y=i) →
          ¬(x=i ∧ z=i) → ¬(y=k ∧ z=k) → x = !i := by decide
      exact step i k _ _ _ h (hab u hu) (hac u hu) (hbc u hu)
    exact Or.inl ⟨always s hs, always t ht⟩

private theorem Avoid.symm {T : Type} {active : T → Prop} {a b : T → Bool}
    {i : Bool} (h : Avoid active a b i) : Avoid active b a i :=
  fun t ht pair => h t ht ⟨pair.2,pair.1⟩

theorem commonLabel {T : Type} {active : T → Prop} {a b c : T → Bool}
    (hab : ∃ i, Avoid active a b i) (hac : ∃ i, Avoid active a c i)
    (hbc : ∃ i, Avoid active b c i) : Together active a b c := by
  obtain ⟨i,hi⟩ := hab
  obtain ⟨j,hj⟩ := hac
  obtain ⟨k,hk⟩ := hbc
  by_cases hij : i = j
  · subst j
    exact commonCentre hi hj hk
  by_cases hik : i = k
  · subst k
    obtain ⟨l,h⟩ := commonCentre hi.symm hk hj
    refine ⟨l,fun s t hs ht => ?_⟩
    rcases h s t hs ht with r|r|r
    · exact Or.inr (Or.inl r)
    · exact Or.inl r
    · exact Or.inr (Or.inr r)
  have hjk : j = k := by
    cases i <;> cases j <;> cases k <;> simp_all
  subst k
  obtain ⟨l,h⟩ := commonCentre hj.symm hk.symm hi
  refine ⟨l,fun s t hs ht => ?_⟩
  rcases h s t hs ht with r|r|r
  · exact Or.inr (Or.inr r)
  · exact Or.inl r
  · exact Or.inr (Or.inl r)

/-- Only the algebraic laws used in the proofs, stated as parameters. -/
class Cost (C : Type) extends LE C, Add C, Zero C where
  refl : ∀ a : C, a ≤ a
  trans : ∀ {a b c : C}, a ≤ b → b ≤ c → a ≤ c
  nonneg : ∀ a : C, 0 ≤ a
  zeroAdd : ∀ a : C, 0 + a = a
  comm : ∀ a b : C, a + b = b + a
  assoc : ∀ a b c : C, a + b + c = a + (b + c)
  plus : ∀ {a b c d : C}, a ≤ b → c ≤ d → a + c ≤ b + d

instance : Cost Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  nonneg := Nat.zero_le
  zeroAdd := Nat.zero_add
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  plus := Nat.add_le_add

variable {C : Type} [Cost C]
instance : Std.Commutative (α := C) (· + ·) := ⟨Cost.comm⟩
instance : Std.Associative (α := C) (· + ·) := ⟨Cost.assoc⟩
instance : Trans (α := C) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Cost.trans⟩
open Cost

theorem addZero (a : C) : a + 0 = a := by rw [comm,zeroAdd]
theorem leSecond (a b : C) : b ≤ a + b := by
  have hl := plus (nonneg a) (refl b)
  rwa [zeroAdd] at hl
theorem leFirst (a b : C) : a ≤ a + b := by rw [comm]; exact leSecond _ _

/-- A distance is only required to obey triangle. -/
structure Dist (X C : Type) [Cost C] where
  d : X → X → C
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable {T X : Type} (d : Dist X C)

def len (f : T → X) : List T → C
  | [] => 0
  | [_] => 0
  | s :: t :: xs => d.d (f s) (f t) + len f (t :: xs)

theorem dropHead (f : T → X) (s : T) (xs : List T) :
    len d f xs ≤ len d f (s :: xs) := by
  cases xs with
  | nil => exact refl _
  | cons t ts => exact leSecond _ _

theorem dropMiddle (f : T → X) (s t : T) (xs : List T) :
    len d f (s :: xs) ≤ len d f (s :: t :: xs) := by
  cases xs with
  | nil => exact nonneg _
  | cons u us =>
    simp only [len]
    rw [← assoc]
    exact plus (d.tri _ _ _) (refl _)

theorem shortAfter (f : T → X) (s : T) {xs ys : List T} (h : xs.Sublist ys) :
    len d f (s :: xs) ≤ len d f (s :: ys) := by
  induction h generalizing s with
  | slnil => exact refl _
  | cons y _ ih => exact Cost.trans (ih s) (dropMiddle d f s y _)
  | cons₂ y _ ih => exact plus (refl _) (ih y)

theorem shortcut (f : T → X) {xs ys : List T} (h : xs.Sublist ys) :
    len d f xs ≤ len d f ys := by
  induction h with
  | slnil => exact refl _
  | cons y _ ih => exact Cost.trans ih (dropHead d f y _)
  | cons₂ y e _ => exact shortAfter d f y e

private theorem charge (a b c r : T → X) (xs : List T)
    (h : ∀ s t, s ∈ xs → t ∈ xs → d.d (r s) (r t) ≤
        d.d (a s) (a t) + d.d (b s) (b t) + d.d (c s) (c t)) :
    len d r xs ≤ len d a xs + len d b xs + len d c xs := by
  induction xs with
  | nil => exact nonneg _
  | cons s ys ih =>
    cases ys with
    | nil => exact nonneg _
    | cons t ts =>
      have head := h s t (by simp) (by simp)
      have tail := ih (fun x y hx hy => h x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
      have e := plus head tail
      simp only [len]
      exact Cost.trans e (by apply le_of_eq'; ac_rfl)
where
  le_of_eq' {a b : C} (e : a = b) : a ≤ b := e ▸ refl a

/-- A point named in a slot is unique, but a slot may be unnamed. -/
def Serves {P : Bool → Type} (req : (i : Bool) → T → Option (P i))
    (p : (i : Bool) → T → P i) (active : T → Prop) (label : T → Bool) :=
  ∀ t, active t → req (label t) t = some (p (label t) t)

def Separated {P : Bool → Type} (p q : (i : Bool) → T → P i) :=
  ∃ i, ∀ t, p i t ≠ q i t

section
variable {P : Bool → Type} {req : (i : Bool) → T → Option (P i)}
         {a b c : (i : Bool) → T → P i} {active : T → Prop} {A B D : T → Bool}

private theorem fromSeparated (ha : Serves req a active A) (hb : Serves req b active B)
    (sep : Separated a b) : ∃ i, Avoid active A B i := by
  obtain ⟨i,hi⟩ := sep
  refine ⟨i, fun t ht same => ?_⟩
  have x := ha t ht
  have y := hb t ht
  rw [same.1] at x
  rw [same.2] at y
  exact hi t (Option.some.inj (x.symm.trans y))

private theorem servesAt (ha : Serves req a active A) {t : T} (ht : active t)
    {i : Bool} (e : A t = i) : req i t = some (a i t) := by
  subst i
  exact ha t ht

private theorem someRequired (ha : Serves req a active A) (hb : Serves req b active B)
    (hc : Serves req c active D) (sepAB : Separated a b)
    (sepAC : Separated a c) (sepBC : Separated b c) :
    ∃ i, ∃ r : T → P i, (∀ t, active t → req i t = some (r t)) ∧
      ∀ s t, active s → active t →
       (r s = a i s ∧ r t = a i t) ∨ (r s = b i s ∧ r t = b i t) ∨
       (r s = c i s ∧ r t = c i t) := by
  obtain ⟨i,h⟩ := commonLabel (fromSeparated ha hb sepAB)
    (fromSeparated ha hc sepAC) (fromSeparated hb hc sepBC)
  let r : T → P i := fun t => (req i t).getD (a i t)
  have matchR : ∀ t x, req i t = some x → r t = x := by
    intro t x hx
    simp [r,hx]
  refine ⟨i,r,?_,?_⟩
  · intro t ht
    have present : ∃ x, req i t = some x := by
      rcases h t t ht ht with v|v|v
      · exact ⟨_,servesAt ha ht v.1⟩
      · exact ⟨_,servesAt hb ht v.1⟩
      · exact ⟨_,servesAt hc ht v.1⟩
    obtain ⟨x,hx⟩ := present
    rw [matchR _ _ hx,hx]
  · intro s t hs ht
    rcases h s t hs ht with v|v|v
    · exact Or.inl ⟨matchR _ _ (servesAt ha hs v.1),matchR _ _ (servesAt ha ht v.2)⟩
    · exact Or.inr (Or.inl ⟨matchR _ _ (servesAt hb hs v.1),matchR _ _ (servesAt hb ht v.2)⟩)
    · exact Or.inr (Or.inr ⟨matchR _ _ (servesAt hc hs v.1),matchR _ _ (servesAt hc ht v.2)⟩)

/-- The two-coordinate splicing lemma. Slot domains are independent and a
request may be one-sided. The active times form an arbitrary subsequence of
the three original paths. The conclusion bounds travel *in the selected
coordinate alone*, so any bit travel can be charged separately. -/
theorem twoCoordinateSplicing (metric : (i : Bool) → Dist (P i) C)
    (xs ys : List T) (sub : xs.Sublist ys)
    (ha : Serves req a (fun t => t ∈ xs) A) (hb : Serves req b (fun t => t ∈ xs) B)
    (hc : Serves req c (fun t => t ∈ xs) D)
    (sepAB : Separated a b) (sepAC : Separated a c) (sepBC : Separated b c) :
    ∃ i, ∃ r : T → P i, (∀ t, t ∈ xs → req i t = some (r t)) ∧
      len (metric i) r xs ≤ len (metric i) (a i) ys +
        len (metric i) (b i) ys + len (metric i) (c i) ys := by
  obtain ⟨i,r,hr,h⟩ := someRequired ha hb hc sepAB sepAC sepBC
  refine ⟨i,r,hr,?_⟩
  apply Cost.trans _ (plus (plus (shortcut (metric i) (a i) sub)
    (shortcut (metric i) (b i) sub)) (shortcut (metric i) (c i) sub))
  apply charge
  intro s t hs ht
  rcases h s t hs ht with v|v|v
  · rw [v.1,v.2]
    exact Cost.trans (leFirst _ _) (leFirst _ _)
  · rw [v.1,v.2]
    exact Cost.trans (leSecond _ _) (leFirst _ _)
  · rw [v.1,v.2]
    exact leSecond _ _
end

/- Window arithmetic for segments containing a reset. Gap encodings include a
left and/or a right centre, even for partial gaps. The fields 'left' and
'right' say which reset times belong to the segment. Costed windows below
omit repetitions at a single point, i.e. a single [leaf] means hold that
leaf throughout all the A-requests in the gap. -/
structure Gap (X : Type) where
  leaf : X
  left : Bool
  right : Bool
  adjacent : left = true ∨ right = true

def legs (z : X) (w : Gap X) (start : Option X) (p : List X) :=
  (if w.left then [z] else start.toList) ++ p ++ (if w.right then [z] else [])

def travel (z : X) (w : Gap X) (start : Option X) (p : List X) :=
  len d id (legs z w start p)

theorem markedLegs (z : X) (w : Gap X) (start : Option X) (p : List X)
    (h : w.leaf ∈ p) :
    travel d z w start [w.leaf] ≤ travel d z w start p := by
  exact shortcut d id (((List.singleton_sublist.mpr h).append_left _).append_right _)

theorem idleLegs (z : X) (w : Gap X) (start : Option X) (p : List X) :
    travel d z w start [] ≤ travel d z w start p := by
  exact shortcut d id (((List.nil_sublist p).append_left _).append_right _)

/-- Cost of the bit serving every marked gap in a triple of free-start paths.
The left and right boundaries may be missing independently, but not both. -/
theorem freeWindow (z : X) (w : Gap X) (p q r : List X) [DecidableEq X] :
    travel d z w none
        (if w.leaf ∈ p ∨ w.leaf ∈ q ∨ w.leaf ∈ r then [w.leaf] else []) ≤
      travel d z w none p + travel d z w none q + travel d z w none r := by
  split
  · next hit =>
      rcases hit with h|h|h
      · exact Cost.trans (markedLegs d z w none p h)
          (Cost.trans (leFirst _ _) (leFirst _ _))
      · exact Cost.trans (markedLegs d z w none q h)
          (Cost.trans (leSecond _ _) (leFirst _ _))
      · exact Cost.trans (markedLegs d z w none r h) (leSecond _ _)
  · exact Cost.trans (idleLegs d z w none p) (Cost.trans (leFirst _ _) (leFirst _ _))

/-- Retain Y except where F visits the leaf. The hard case has no reset
on the left and incurs entry from the original bit, not from the centre.
The hypothesis 'adjacent' forces an exit to the centre in this case. -/
theorem overlayWindow (z o : X) (w : Gap X) (y f : List X) [DecidableEq X]
    (symm : ∀ x, d.d z x = d.d x z) :
    travel d z w (some o) (if w.leaf ∈ f then [w.leaf] else y) ≤
      travel d z w (some o) y + (travel d z w none f + travel d z w none f) := by
  split
  · next hit =>
      have pay := markedLegs d z w none f hit
      cases hl : w.left with
      | true =>
        have e : travel d z w (some o) [w.leaf] = travel d z w none [w.leaf] := by
          simp [travel,legs,hl]
        rw [e]
        exact Cost.trans pay (Cost.trans (leFirst _ _) (leSecond _ _))
      | false =>
        have hr := w.adjacent.resolve_left (by simp [hl])
        have yy := idleLegs d z w (some o) y
        have yf : d.d o z ≤ travel d z w (some o) y := by
          simpa only [travel, legs, hl, hr, Bool.false_eq_true, if_false, if_true,
            Option.toList, List.cons_append, List.nil_append, len, id_eq, addZero] using yy
        have ff : d.d w.leaf z ≤ travel d z w none f := by
          simpa only [travel, legs, hl, hr, Bool.false_eq_true, if_false, if_true,
            Option.toList, List.cons_append, List.nil_append, len, id_eq, addZero] using pay
        have tri := d.tri o z w.leaf
        rw [symm w.leaf] at tri
        have e := plus (Cost.trans tri (plus yf ff)) ff
        rw [assoc] at e
        have u : travel d z w (some o) [w.leaf] = d.d o w.leaf + d.d w.leaf z := by
          simp [travel,legs,hl,hr,len,addZero]
        rw [u]
        exact e
  · exact leFirst _ _

/-- At an A-request, if the optimal solution Y and the slot-bit path F
disagree in the common slot, then keeping Y's other slot and the union of
bit coverages always serves the projected request. -/
theorem overlayCovers {y iY jY iF : X} {allowedI allowedJ Ybit Fbit : Prop}
    (servesY : (allowedI ∧ iY = y) ∨ (allowedJ ∧ jY = y) ∨ Ybit)
    (servesF : (allowedI ∧ iF = y) ∨ Fbit)
    (apart : iY ≠ iF) : (allowedJ ∧ jY = y) ∨ Ybit ∨ Fbit := by
  rcases servesY with a|b|c
  · rcases servesF with h|h
    · exact False.elim (apart (a.2.trans h.2.symm))
    · exact Or.inr (Or.inr h)
  · exact Or.inl b
  · exact Or.inr (Or.inl c)

def total {G : Type} (price : G → C) : List G → C
  | [] => 0
  | w :: ws => price w + total price ws

theorem allWindows {G : Type} (q a b c : G → C) (ws : List G)
    (step : ∀ w, q w ≤ a w + (b w + c w)) :
    total q ws ≤ total a ws + (total b ws + total c ws) := by
  induction ws with
  | nil => exact nonneg _
  | cons w ws ih =>
      simp only [total]
      apply Cost.trans (plus (step w) ih)
      have e : a w + (b w + c w) + (total a ws + (total b ws + total c ws)) =
          a w + total a ws + (b w + total b ws + (c w + total c ws)) := by ac_rfl
      rw [e]
      exact refl _

/-- Across all windows, accounting for the original bit position in a
possible partial gap and both the entry and exit of complete gaps. -/
theorem overlayBound [DecidableEq X] (z o : X) (symm : ∀ x, d.d z x = d.d x z)
    (windows : List (Gap X × List X × List X)) :
    total (fun w => travel d z w.1 (some o)
      (if w.1.leaf ∈ w.2.2 then [w.1.leaf] else w.2.1)) windows ≤
      total (fun w => travel d z w.1 (some o) w.2.1) windows +
      (total (fun w => travel d z w.1 none w.2.2) windows +
       total (fun w => travel d z w.1 none w.2.2) windows) := by
  apply allWindows
  intro w
  exact overlayWindow d z o w.1 w.2.1 w.2.2 symm

theorem freeBitBound [DecidableEq X] (z : X)
    (windows : List (Gap X × List X × List X × List X)) :
    total (fun w => travel d z w.1 none
      (if w.1.leaf ∈ w.2.1 ∨ w.1.leaf ∈ w.2.2.1 ∨ w.1.leaf ∈ w.2.2.2 then [w.1.leaf] else []))
      windows ≤
      total (fun w => travel d z w.1 none w.2.1) windows +
      (total (fun w => travel d z w.1 none w.2.2.1) windows +
       total (fun w => travel d z w.1 none w.2.2.2) windows) := by
  apply allWindows
  intro w
  rw [← assoc]
  exact freeWindow d z w.1 w.2.1 w.2.2.1 w.2.2.2

/-- Distance from an initial point to any later visit is paid by the path. -/
theorem prefixTravel (o x : X) (p : List X) (h : x ∈ p) :
    d.d o x ≤ len d id (o :: p) := by
  have e := shortcut d id ((List.singleton_sublist.mpr h).cons₂ o)
  simpa only [len,id_eq,addZero] using e

/-- A common visit anywhere along the two paths lets us prepend O to F.
A visit at F's initial point is included, with no earlier travel required. -/
theorem meeting (o x y : X) (p q : List X) (h : y ∈ p) (k : y ∈ x :: q)
    (symm : ∀ a b, d.d a b = d.d b a) (zero : ∀ a, d.d a a = 0) :
    len d id (o :: x :: q) ≤ len d id (o :: p) +
      (len d id (x :: q) + len d id (x :: q)) := by
  have a := prefixTravel d o y p h
  have b : d.d y x ≤ len d id (x :: q) := by
    rcases List.mem_cons.mp k with same | later
    · rw [same, zero]
      exact nonneg _
    · rw [symm y x]
      exact prefixTravel d x y q later
  have c := Cost.trans (d.tri o y x) (plus a b)
  rw [← assoc]
  exact plus c (refl _)

/-- The two retained coordinates may meet at different times. The bit
uses a reset as its witness, whereas the slot uses any common visit. -/
theorem twoMeetings {W : Type} (e : Dist W C)
    (o x y : X) (p q : List X) (h : y ∈ p) (k : y ∈ x :: q)
    (o' x' z : W) (p' q' : List W) (h' : z ∈ p') (k' : z ∈ x' :: q')
    (symm : ∀ a b, d.d a b = d.d b a) (zero : ∀ a, d.d a a = 0)
    (symm' : ∀ a b, e.d a b = e.d b a) (zero' : ∀ a, e.d a a = 0) :
    len d id (o :: x :: q) + len e id (o' :: x' :: q') ≤
      (len d id (o :: p) + len e id (o' :: p')) +
      ((len d id (x :: q) + len e id (x' :: q')) +
       (len d id (x :: q) + len e id (x' :: q'))) := by
  apply Cost.trans (plus (meeting d o x y p q h k symm zero)
    (meeting e o' x' z p' q' h' k' symm' zero'))
  have reorder (a b c f : C) :
      a + (b + b) + (c + (f + f)) = a + c + (b + f + (b + f)) := by ac_rfl
  rw [reorder]
  exact refl _

end Bypass

namespace Bypass
open Cost
variable {C X Y T : Type} [Cost C]
/-- The two independent odometers and current positions. -/
structure State (X Y C : Type) where
  x : X
  y : Y
  a : C
  b : C

variable (d : Dist X C) (e : Dist Y C)
variable [DecidableEq X] [DecidableEq Y] [DecidableLE C]

/-- Executable Balance transition. Stay when served, break cost ties in
favour of the first coordinate. (none, none) is outside the model. -/
def step (s : State X Y C) (r : Option X × Option Y) : State X Y C :=
  if r.1 = some s.x ∨ r.2 = some s.y then s
  else
    match r with
    | (none,none) => s
    | (some x,none) => {s with x := x, a := s.a + d.d s.x x}
    | (none,some y) => {s with y := y, b := s.b + e.d s.y y}
    | (some x,some y) =>
        if s.a + d.d s.x x ≤ s.b + e.d s.y y
        then {s with x := x, a := s.a + d.d s.x x}
        else {s with y := y, b := s.b + e.d s.y y}

def balance (o : X) (p : Y) (rs : List (Option X × Option Y)) :=
  rs.foldl (step d e) ⟨o,p,0,0⟩

def score (s : State X Y C) := s.a + s.b

/-- Service and exact per-coordinate travel accounting at every prefix. -/
theorem stepCorrect (dx : ∀ x, d.d x x = 0) (dy : ∀ y, e.d y y = 0)
    (s : State X Y C) (r : Option X × Option Y) (valid : r ≠ (none,none)) :
    let t := step d e s r
    (r.1 = some t.x ∨ r.2 = some t.y) ∧
     t.a = s.a + d.d s.x t.x ∧ t.b = s.b + e.d s.y t.y := by
  dsimp only [step]
  split
  · next h => exact ⟨h,by simp [dx,addZero], by simp [dy,addZero]⟩
  · rcases r with ⟨_|x,_|y⟩
    · exact False.elim (valid rfl)
    · simp [dx,addZero]
    · simp [dy,addZero]
    · dsimp only; split <;> simp [dx,dy,addZero]

/-- Project one transition onto a coordinate with a named point. -/
def LegalUpdate (x : X) (a b : C) (point x' : X) (a' b' : C) :=
  (x' = x ∧ a' = a ∧ b' = b) ∨
  (x' = point ∧ a' = a + d.d x point ∧ b' = b) ∨
  (x' = x ∧ a' = a ∧ b' ≤ a + d.d x point)

theorem namedLeft (totalOrder : ∀ a b : C, a ≤ b ∨ b ≤ a)
    (s : State X Y C) (r : Option X × Option Y) (point : X) (h : r.1 = some point) :
    let t := step d e s r
    LegalUpdate d s.x s.a s.b point t.x t.a t.b := by
  rcases r with ⟨l,r⟩
  change l = some point at h
  subst l
  dsimp only [step]
  split
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · cases r with
    | none => exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    | some y =>
      dsimp only; split
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
      · next h =>
          exact Or.inr (Or.inr ⟨rfl,rfl,(totalOrder _ _).resolve_left h⟩)

theorem namedRight (s : State X Y C) (r : Option X × Option Y) (point : Y)
    (h : r.2 = some point) :
    let t := step d e s r
    LegalUpdate e s.y s.b s.a point t.y t.b t.a := by
  rcases r with ⟨l,r⟩
  change r = some point at h
  subst r
  dsimp only [step]
  split
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · cases l with
    | none => exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    | some x =>
      dsimp only; split
      · next h => exact Or.inr (Or.inr ⟨rfl,rfl,h⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

omit [DecidableEq X] [DecidableLE C] in
private theorem oneStepBudget (x : X) (a b : C) (point x' : X) (a' b' K : C)
    (ps : List X) (valid : LegalUpdate d x a b point x' a' b')
    (ha : a + len d id (x :: point :: ps) ≤ K) (hb : b ≤ K) :
    a' + len d id (x' :: ps) ≤ K ∧ b' ≤ K := by
  have drop := Cost.trans (plus (refl a) (dropMiddle d id x point ps)) ha
  have atPoint : a + d.d x point + len d id (point :: ps) ≤ K := by
    rw [assoc]
    exact ha
  rcases valid with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩
  · exact ⟨drop,hb⟩
  · exact ⟨atPoint,hb⟩
  · exact ⟨drop, Cost.trans h (Cost.trans (leFirst _ _) atPoint)⟩

/- If one slot is named throughout, its remaining itinerary plus spent
travel and its partner's spent travel both remain within the same budget. -/
omit [DecidableEq X] [DecidableLE C] in
theorem itineraryInvariant {S R : Type} (move : S → R → S)
    (loc : S → X) (own other : S → C) (name : R → Option X)
    (legal : ∀ s r x, name r = some x →
      LegalUpdate d (loc s) (own s) (other s) x (loc (move s r)) (own (move s r)) (other (move s r)))
    (s : S) (rs : List R) (ps : List X) (K : C) (named : rs.map name = ps.map some)
    (ha : own s + len d id (loc s :: ps) ≤ K) (hb : other s ≤ K) :
    own (rs.foldl move s) ≤ K ∧ other (rs.foldl move s) ≤ K := by
  induction rs generalizing s ps with
  | nil =>
    cases ps with
    | nil =>
      rw [len,addZero] at ha
      exact ⟨ha,hb⟩
    | cons => simp at named
  | cons r rs ih =>
    cases ps with
    | nil => simp at named
    | cons p ps =>
      simp only [List.map_cons,List.cons.injEq] at named
      have z := oneStepBudget d _ _ _ _ _ _ _ K ps (legal s r p named.1) ha hb
      exact ih (move s r) ps named.2 z.1 z.2
end Bypass
namespace Bypass
open Cost
variable {C X Y T : Type} [Cost C] (d : Dist X C) (e : Dist Y C)

def itinerary (o : X) (ts : List T) (p : T → X) :=
  len d id (o :: ts.map p)

def named (ts : List T) (r : T → Option X) (p : T → X) :=
  ∀ t, t ∈ ts → r t = some (p t)

def boundedBy (result : C) (o : X) (ts : List T) (r : T → Option X) :=
  ∀ p : T → X, named ts r p → result ≤ itinerary d o ts p + itinerary d o ts p

def lowPath (ts : List T) (r : T → Option X) (F : C) :=
  ∃ p : T → X, named ts r p ∧ len d id (ts.map p) ≤ F

/-- If the named path and the offline coordinate ever meet, approach the
first request via the meeting. Otherwise the partner serves everything. -/
private theorem balanceComparison
    (symm : ∀ a b, d.d a b = d.d b a) (zero : ∀ a, d.d a a = 0)
    (ts : List T) (r : T → Option X) (s : T → Option Y)
    (o : X) (p : Y) (x : T → X) (y : T → Y)
    (A D F : C) (boundX : boundedBy d A o ts r) (boundY : boundedBy e A p ts s)
    (hx : itinerary d o ts x ≤ D) (hy : itinerary e p ts y ≤ D)
    (covers : ∀ t, t ∈ ts → r t = some (x t) ∨ s t = some (y t))
    (low : lowPath d ts r F) :
    A ≤ (D + (F + F)) + (D + (F + F)) := by
  obtain ⟨q,namedQ,cheapQ⟩ := low
  by_cases h : ∃ t, t ∈ ts ∧ r t = some (x t)
  · obtain ⟨t,ht,hit⟩ := h
    have use := boundX q namedQ
    have xt : x t ∈ ts.map x := List.mem_map_of_mem ht
    have qt : x t ∈ ts.map q := by
      have eq := Option.some.inj (hit.symm.trans (namedQ t ht))
      rw [eq]
      exact List.mem_map_of_mem ht
    have first : itinerary d o ts q ≤ D + (F + F) := by
      unfold itinerary
      cases eQ : ts.map q with
      | nil => rw [eQ] at qt; contradiction
      | cons f rest =>
        rw [eQ] at qt cheapQ
        exact Cost.trans (meeting d o f (x t) _ _ xt qt symm zero)
          (plus hx (plus cheapQ cheapQ))
    exact Cost.trans use (plus first first)
  · have allY : named ts s y := fun t ht =>
      (covers t ht).resolve_left (fun a => h ⟨t,ht,a⟩)
    have pay : itinerary e p ts y ≤ D + (F + F) := Cost.trans hy (leFirst _ _)
    exact Cost.trans (boundY y allY) (plus pay pay)

variable [DecidableEq X] [DecidableEq Y] [DecidableLE C]

theorem leftRoute (totalOrder : ∀ a b : C, a ≤ b ∨ b ≤ a)
    (ts : List T) (r : T → Option X × Option Y) (o : X) (p : Y) :
    boundedBy d (score (balance d e o p (ts.map r))) o ts (fun t => (r t).1) := by
  intro q h
  have eq : (ts.map r).map Prod.fst = (ts.map q).map some := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left h
  have both := itineraryInvariant d (step d e) State.x State.a State.b Prod.fst
    (namedLeft d e totalOrder) ⟨o,p,0,0⟩ (ts.map r) (ts.map q) (itinerary d o ts q)
    eq (by simp [itinerary,zeroAdd]; exact refl _) (nonneg _)
  exact plus both.1 both.2

theorem rightRoute (ts : List T) (r : T → Option X × Option Y) (o : X) (p : Y) :
    boundedBy e (score (balance d e o p (ts.map r))) p ts (fun t => (r t).2) := by
  intro q h
  have eq : (ts.map r).map Prod.snd = (ts.map q).map some := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left h
  have both := itineraryInvariant e (step d e) State.y State.b State.a Prod.snd
    (namedRight d e) ⟨o,p,0,0⟩ (ts.map r) (ts.map q) (itinerary e p ts q)
    eq (by simp [itinerary,zeroAdd]; exact refl _) (nonneg _)
  exact plus both.2 both.1

/-- The actual Balance function costs at most 2D+4F. D may bound any
offline solution's cost. F must bound a free itinerary in at least one
coordinate that is named throughout. No restriction on the other side. -/
theorem balanceBound (totalOrder : ∀ a b : C, a ≤ b ∨ b ≤ a)
    (sx : ∀ a b, d.d a b = d.d b a) (zx : ∀ a, d.d a a = 0)
    (sy : ∀ a b, e.d a b = e.d b a) (zy : ∀ a, e.d a a = 0)
    (ts : List T) (r : T → Option X × Option Y)
    (o : X) (p : Y) (x : T → X) (y : T → Y) (D F : C)
    (offline : itinerary d o ts x + itinerary e p ts y ≤ D)
    (covers : ∀ t, t ∈ ts → (r t).1 = some (x t) ∨ (r t).2 = some (y t))
    (low : lowPath d ts (fun t => (r t).1) F ∨ lowPath e ts (fun t => (r t).2) F) :
    score (balance d e o p (ts.map r)) ≤ (D + (F + F)) + (D + (F + F)) := by
  have hx := Cost.trans (leFirst _ _) offline
  have hy := Cost.trans (leSecond _ _) offline
  have l := leftRoute d e totalOrder ts r o p
  have g := rightRoute d e ts r o p
  rcases low with left|right
  · exact balanceComparison d e sx zx ts _ _ o p x y _ D F l g hx hy covers left
  · exact balanceComparison e d sy zy ts _ _ p o y x _ D F g l hy hx
      (fun t ht => (covers t ht).symm) right
end Bypass

namespace Bypass
open Cost
variable {C T X : Type} [Cost C]

theorem travelMap (d : Dist X C) (f : T → X) (xs : List T) :
    len d id (xs.map f) = len d f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons] at ih
      rw [List.map_cons,List.map_cons,len,len,ih]
      rfl

/-- From three separated free solutions to the actual two-coordinate
start-up inequality. The paths are given only at the request times, so
their terminal movement, if any, is not needed in the bound. -/
theorem oneSidedStartup {P : Bool → Type}
    [DecidableEq (P false)] [DecidableEq (P true)] [DecidableLE C]
    (totalOrder : ∀ a b : C, a ≤ b ∨ b ≤ a)
    (metric : (i : Bool) → Dist (P i) C)
    (symm : ∀ i a b, (metric i).d a b = (metric i).d b a)
    (zero : ∀ i a, (metric i).d a a = 0)
    (ts : List T) (req : (i : Bool) → T → Option (P i))
    (o : P false) (p : P true) (x : T → P false) (y : T → P true)
    (D : C) (offline : itinerary (metric false) o ts x + itinerary (metric true) p ts y ≤ D)
    (covers : ∀ t, t ∈ ts → req false t = some (x t) ∨ req true t = some (y t))
    (a b c : (i : Bool) → T → P i) (A B E : T → Bool)
    (ha : Serves req a (fun t => t ∈ ts) A) (hb : Serves req b (fun t => t ∈ ts) B)
    (hc : Serves req c (fun t => t ∈ ts) E)
    (sepAB : Separated a b) (sepAC : Separated a c) (sepBC : Separated b c) :
    let paths := fun i => len (metric i) (a i) ts + len (metric i) (b i) ts +
      len (metric i) (c i) ts
    let F := paths false + paths true
    score (balance (metric false) (metric true) o p
      (ts.map (fun t => (req false t,req true t)))) ≤ (D + (F + F)) + (D + (F + F)) := by
  intro paths F
  apply balanceBound (metric false) (metric true) totalOrder
    (symm false) (zero false) (symm true) (zero true) ts
    (fun t => (req false t, req true t)) o p x y D F offline covers
  obtain ⟨i,r,allTimes,cheap⟩ := twoCoordinateSplicing metric ts ts
    (List.Sublist.refl ts) ha hb hc sepAB sepAC sepBC
  have bound : len (metric i) id (ts.map r) ≤ paths i := by
    rw [travelMap]
    exact cheap
  cases i with
  | false => exact Or.inl ⟨r,allTimes,Cost.trans bound (leFirst _ _)⟩
  | true => exact Or.inr ⟨r,allTimes,Cost.trans bound (leSecond _ _)⟩

end Bypass
