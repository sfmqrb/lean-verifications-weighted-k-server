import OnlineDoubling
import Servers
import BasicServer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The one-heavy induction step

If the proximity graph is disconnected, run one smaller strategy for each
connected component. Budgeted offline paths project simultaneously to
the routed subsequences, with the sum of their projected costs exactly
equal to the original cost.
In the other case run the inductive algorithm on the lights. The relocation
proof activates a free light only at the first request it serves.
-/
noncomputable section

namespace Online

private theorem forced_leg {S : Type} {d : S → S → ℝ} (m : Phase.DistLaws d)
    {x z : S} {rs : List (S → Prop)} {v : ℝ} (h : Phase.Path d x rs z v)
    {r : S → Prop} {y : S} (only : ∀ s, r s → s = y) (e : rs = [r]) :
    d x y + d y z ≤ v := by
  induction h with
  | idle => cases e
  | @move a b c rs s _ ih => linarith only [m.tri a b y,ih e]
  | @hit a b rs p t ha next _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rw [only a ha,m.zero,zero_add]
    rw [← only a ha]
    exact next.direct m

variable {X I : Type} [Fintype I] {D : X → X → ℝ} {w : I → ℝ}

/-- With one server every requested state is forced, even for a pseudometric. -/
theorem one_server (metric : Phase.DistLaws D) (pos : ∀ i, 0 ≤ w i)
    (one : Fintype.card I = 1) : Competitive (weighted w D) serves (fun _ => True) 1 := by
  intro O
  obtain ⟨i,uniq⟩ := Fintype.card_eq_one_iff.mp one
  let m := weighted_laws metric pos
  let Inv := fun (rs : List X) (x : I → X) (t : ℝ) =>
    ∀ z v, Phase.Path (weighted w D) O (rs.map serves) z v → t + weighted w D x z ≤ v
  have base : Inv [] O 0 := fun _ _ h => by rw [zero_add]; exact h.direct m
  have step (rs : List X) (r : X) (x : I → X) (t : ℝ) (_ : True) (h : Inv rs x t) :
      ∃ y, serves r y ∧ Inv (rs ++ [r]) y (t + weighted w D x y) := by
    let y : I → X := fun _ => r
    refine ⟨y,⟨i,rfl⟩,?_⟩
    intro z v full
    have forced : ∀ q, serves r q → q = y := by
      rintro q ⟨j,eq⟩
      funext k
      rw [show k = j from (uniq k).trans (uniq j).symm]
      exact eq
    obtain ⟨a,u,c,h₁,h₂,s⟩ := full.split_aux (rs.map serves) [serves r] (by simp)
    linarith only [s,h a u h₁,forced_leg m h₂ forced rfl,m.tri x a y]
  obtain ⟨A,va,bound⟩ := followInvariant (d := weighted w D) (hit := serves)
    (ok := fun _ => True) ⟨trivial,fun _ _ _ => ⟨trivial,trivial⟩⟩ O Inv base step
  refine ⟨A,va,?_⟩
  intro rs _ P opt
  obtain ⟨y,path⟩ := opt.1
  rw [one_mul]
  exact (le_add_of_nonneg_right (m.nn _ _)).trans (bound _ trivial y _ path)

end Online

namespace HeavyServer
open Online

variable {I J X : Type} [Fintype I] [Fintype J] {D : X → X → ℝ}
  {w : I → ℝ} {O : I → X} {B U : ℝ}

theorem single_coordinate (m : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (x y : I → X) (i : I) : D (x i) (y i) ≤ weighted w D x y := by
  have h (j : I) (_ : j ∈ (Finset.univ : Finset I)) :
      0 ≤ w j * D (x j) (y j) :=
    mul_nonneg (le_trans zero_le_one (large _)) (m.nn _ _)
  exact le_trans (le_mul_of_one_le_left (m.nn _ _) (large i))
    (Finset.single_le_sum h (Finset.mem_univ i))

/-- A nonempty proper set of labels separated from its complement. -/
def Cut (D : X → X → ℝ) (O : I → X) (B : ℝ) (p : I → Prop) : Prop :=
  (∃ i, p i) ∧ (∃ j, ¬p j) ∧ ∀ i j, p i → ¬p j → 2*B < D (O i) (O j)

/-- In the absence of such a cut, grow a set of n+1 labelled vertices
within radius 2nB from a given label. -/
theorem grow (m : Phase.DistLaws D) (hB : 0 ≤ B) (connected : ¬ ∃ p, Cut D O B p)
    (i : I) (n : ℕ) (bound : n < Fintype.card I) :
    ∃ s : Finset I, s.card = n+1 ∧ ∀ j ∈ s, D (O i) (O j) ≤ 2*n*B := by
  classical
  induction n with
  | zero =>
    refine ⟨{i},by simp,?_⟩
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simp [m.zero]
  | succ n ih =>
    obtain ⟨s,sc,rad⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have outside : ∃ j, j ∉ s := by
      by_contra bad
      have all : s = Finset.univ := by
        ext x
        exact iff_of_true (by by_contra h; exact bad ⟨x,h⟩) (Finset.mem_univ x)
      rw [all,Finset.card_univ] at sc
      omega
    have near : ∃ j k, j ∈ s ∧ k ∉ s ∧ D (O j) (O k) ≤ 2*B := by
      by_contra bad
      apply connected
      refine ⟨(· ∈ s),⟨u,hu⟩,outside,?_⟩
      exact fun j k a b => lt_of_not_ge (fun h => bad ⟨j,k,a,b,h⟩)
    obtain ⟨j,k,hj,hk,h⟩ := near
    refine ⟨insert k s,by rw [Finset.card_insert_of_not_mem hk,sc],?_⟩
    intro a ha
    rw [Nat.cast_succ]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · linarith only [m.tri (O i) (O j) (O a),rad j hj,h]
    · linarith only [rad a ha,hB]

theorem diameter (m : Phase.DistLaws D) (hB : 0 ≤ B) (connected : ¬ ∃ p, Cut D O B p)
    (i j : I) : D (O i) (O j) ≤ 2*(↑(Fintype.card I - 1) : ℝ)*B := by
  have size : 0 < Fintype.card I := @Fintype.card_pos _ _ ⟨i⟩
  obtain ⟨s,sc,rad⟩ := grow m hB connected i (Fintype.card I - 1) (by omega)
  rw [Finset.eq_univ_of_card s (by omega)] at rad
  exact rad j (Finset.mem_univ _)


def sub {Y : Type} (p : I → Prop) (x : I → Y) (i : Subtype p) : Y := x i.val

section Split

variable (p : I → Prop) [DecidablePred p]

def glue (x : Subtype p → X) (y : {i // ¬p i} → X) (i : I) : X :=
  if h : p i then x ⟨i,h⟩ else y ⟨i,h⟩

theorem split_dist (x y : I → X) :
    weighted w D x y =
      weighted (sub p w) D (sub p x) (sub p y) +
      weighted (sub (fun i => ¬ p i) w) D (sub (fun i => ¬ p i) x) (sub (fun i => ¬ p i) y) :=
  (Fintype.sum_subtype_add_sum_subtype p (fun i => w i * D (x i) (y i))).symm

theorem glue_dist (x x' : Subtype p → X) (y y' : {i // ¬p i} → X) :
    weighted w D (glue p x y) (glue p x' y') =
      weighted (sub p w) D x x' + weighted (sub (fun i => ¬ p i) w) D y y' := by
  have g₁ (a : Subtype p → X) (b : {i // ¬p i} → X) : sub p (glue p a b) = a := by
    funext i
    simp only [sub,glue,dif_pos i.property]
  have g₂ (a : Subtype p → X) (b : {i // ¬p i} → X) :
      sub (fun i => ¬p i) (glue p a b) = b := by
    funext i
    simp only [sub,glue,dif_neg i.property]
  rw [split_dist p,g₁,g₁,g₂,g₂]

end Split

/-- The induction hypothesis applies to all smaller nonempty instances, including
those consisting entirely of unit servers. -/
def Smaller (I : Type) [Fintype I] (D : X → X → ℝ) (U : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (v : J → ℝ) (g : J), Fintype.card J < Fintype.card I →
    (∀ j, 1 ≤ v j) → (∀ j, j ≠ g → v j = 1) →
      Competitive (weighted v D) serves (fun _ => True) U

theorem path_price (m : Phase.DistLaws D) (u : 0 ≤ U)
    {v : J → ℝ} (pos : ∀ j, 0 ≤ v j)
    (c : Competitive (weighted v D) serves (fun _ => True) U)
    (Q : J → X) [Nonempty J] :
    ∃ A, Valid serves (fun _ => True) Q A ∧
      ∀ t z T, Phase.Path (weighted v D) Q (t.map serves) z T → cost (weighted v D) A t ≤ U*T := by
  obtain ⟨A,va,bound⟩ := c Q
  refine ⟨A,va,?_⟩
  intro t z T path
  obtain ⟨P,opt⟩ := (weighted_regular m pos Q t trivial).1
  exact le_trans (bound t trivial _ opt) (mul_le_mul_of_nonneg_left (opt.2 _ _ path) u)

theorem component (m : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1)
    (u : 0 ≤ U) (ih : Smaller I D U) (O : I → X)
    (p : I → Prop) [DecidablePred p] (inh : ∃ i, p i) (proper : ∃ j, ¬p j) :
    ∃ A, Valid serves (fun _ => True) (sub p O) A ∧
      ∀ t z T, Phase.Path (weighted (sub p w) D) (sub p O) (t.map serves) z T →
        cost (weighted (sub p w) D) A t ≤ U*T := by
  obtain ⟨i,hi⟩ := inh
  obtain ⟨j,hj⟩ := proper
  let g : Subtype p := if he : p h then ⟨h,he⟩ else ⟨i,hi⟩
  have comp : Competitive (weighted (sub p w) D) serves (fun _ => True) U := by
    refine ih _ _ g (Fintype.card_subtype_lt hj) (fun a => large a.val) ?_
    intro a ne
    apply unit
    intro eq
    have yes : p h := eq ▸ a.property
    exact ne (Subtype.ext (by simpa only [g,dif_pos yes] using eq))
  letI : Nonempty (Subtype p) := ⟨g⟩
  exact path_price m u (fun (a : Subtype p) => le_trans zero_le_one (large a.val)) comp _

section AllComponents
variable {C : Type} [Fintype C] [DecidableEq C] (group : I → C) (route : X → C)

abbrev atGroup (c : C) := fun i => group i = c

def routed (c : C) (t : List X) := t.filter fun r => decide (route r = c)

/-- The movement cost partitions exactly over all classes. -/
theorem group_dist (x y : I → X) :
    weighted w D x y = ∑ c, weighted (sub (atGroup group c) w) D
      (sub (atGroup group c) x) (sub (atGroup group c) y) :=
  (Fintype.sum_fiberwise group (fun i => w i * D (x i) (y i))).symm

/-- Restrict the budget witness once to every component. Moves project to all
classes, while only the class of the serving label processes each request. -/
theorem group_paths (m : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (correct : ∀ i r, D (O i) r ≤ B → route r = group i)
    {x z : I → X} {vs : List ((I → X) → Prop)} {P : ℝ}
    (path : Phase.Path (weighted w D) x vs z P)
    (cap : weighted w D O x + P ≤ B) (rs : List X) (eq : vs = rs.map serves) :
    ∃ t : C → ℝ, (∑ c, t c) = P ∧ ∀ c,
      Phase.Path (weighted (sub (atGroup group c) w) D) (sub (atGroup group c) x)
        ((routed route c rs).map serves) (sub (atGroup group c) z) (t c) := by
  have M := weighted_laws m (fun i => le_trans zero_le_one (large i))
  induction path generalizing rs with
  | idle x =>
    have e : rs = [] := by simpa using eq.symm
    subst rs
    exact ⟨fun _ => 0,by simp,fun _ => .idle _⟩
  | @move x y z ts t _ ih =>
    obtain ⟨u,price,paths⟩ := ih (by linarith only [cap,M.tri O x y]) rs eq
    refine ⟨fun c => weighted (sub (atGroup group c) w) D
      (sub (atGroup group c) x) (sub (atGroup group c) y) + u c,?_,fun c => .move (paths c)⟩
    rw [Finset.sum_add_distrib,price,group_dist group x y]
  | @hit x z ts q t served tail ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨rfl,he⟩ := List.cons.inj eq
      obtain ⟨i,hi⟩ := served
      have close : D (O i) r ≤ B := by
        rw [← hi]
        exact le_trans (single_coordinate m large O x i)
          (le_trans (le_add_of_nonneg_right ((M.nn _ _).trans (tail.direct M))) cap)
      obtain ⟨u,price,paths⟩ := ih cap rs he
      refine ⟨u,price,?_⟩
      intro c
      simp only [routed,List.filter_cons,decide_eq_true_eq]
      split
      · next h => exact .hit ⟨⟨i,(correct i r close).symm.trans h⟩,hi⟩ (paths c)
      · exact paths c

variable (A : ∀ c, Strategy X (Subtype (atGroup group c) → X))

def parallel : Strategy X (I → X) := fun t i =>
  A (group i) (routed route (group i) t) ⟨i,rfl⟩

omit [Fintype I] [Fintype C] in
theorem parallel_state (c : C) (t : List X) :
    sub (atGroup group c) (parallel group route A t) = A c (routed route c t) := by
  funext i
  obtain ⟨i,hi⟩ := i
  change group i = c at hi
  subst c
  rfl

omit [Fintype I] [Fintype C] in
theorem parallel_valid (valid : ∀ c, Valid serves (fun _ => True) (sub (atGroup group c) O) (A c)) :
    Valid serves (fun _ => True) O (parallel group route A) := by
  constructor
  · funext i
    exact congrFun (valid (group i)).1 ⟨i,rfl⟩
  intro t r _
  obtain ⟨i,hit⟩ := (valid (route r)).2 (routed route (route r) t) r trivial
  have eq := congrFun (parallel_state group route A (route r) (t ++ [r])) i
  simp only [routed,List.filter_append,List.filter_singleton,decide_eq_true_eq,
    decide_true,cond_true] at eq
  exact ⟨i.val,eq.trans hit⟩

theorem parallel_cost (m : Phase.DistLaws D) (t : List X) :
    cost (weighted w D) (parallel group route A) t =
      ∑ c, cost (weighted (sub (atGroup group c) w) D) (A c) (routed route c t) := by
  induction t using List.reverseRecOn with
  | nil => simp [routed]
  | append_singleton t r ih =>
    rw [cost_snoc,ih,group_dist group,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [parallel_state,parallel_state]
    by_cases e : route r = c
    · simp [routed,List.filter_append,e,cost_snoc]
    · simp [routed,List.filter_append,e,weighted,m.zero]

end AllComponents

/-- The connected components of the graph on initial positions with
an edge whenever the distance is at most twice the budget. -/
def clusters (D : X → X → ℝ) (O : I → X) (B : ℝ) : Setoid I :=
  Relation.EqvGen.setoid (fun i j => D (O i) (O j) ≤ 2*B)

omit [Fintype I] in
theorem cluster_side (m : Phase.DistLaws D) {p : I → Prop} (sep : Cut D O B p)
    {i j : I} (same : Quotient.mk (clusters D O B) i = Quotient.mk (clusters D O B) j) :
    p i ↔ p j := by
  have chain : Relation.EqvGen (fun a b => D (O a) (O b) ≤ 2*B) i j := Quotient.exact same
  clear same
  induction chain with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right
  | rel i j near =>
    constructor
    · exact fun hi => Classical.byContradiction fun hj => not_lt_of_ge near (sep.2.2 i j hi hj)
    · intro hj
      apply Classical.byContradiction
      intro hi
      rw [m.sym] at near
      exact not_lt_of_ge near (sep.2.2 j i hj hi)

omit [Fintype I] in
theorem cut_iff_components (m : Phase.DistLaws D) :
    (∃ p, Cut D O B p) ↔ ∃ i j, Quotient.mk (clusters D O B) i ≠ Quotient.mk (clusters D O B) j := by
  constructor
  · rintro ⟨p,sep⟩
    obtain ⟨i,hi⟩ := sep.1
    obtain ⟨j,hj⟩ := sep.2.1
    exact ⟨i,j,fun e => hj ((cluster_side m sep e).mp hi)⟩
  · rintro ⟨i,j,ne⟩
    let group := Quotient.mk (clusters D O B)
    refine ⟨fun a => group i = group a,⟨i,rfl⟩,⟨j,ne⟩,?_⟩
    intro a b left right
    apply lt_of_not_ge
    exact fun e => right (left.trans (Quotient.sound (Relation.EqvGen.rel a b e)))

/-- Use all connected components at once. The supplied cut only proves
that there are at least two, making every single component smaller. -/
theorem disconnected (m : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) (u : 0 ≤ U)
    (ih : Smaller I D U) (p : I → Prop) (sep : Cut D O B p) :
    ∃ A, Valid serves (fun _ => True) O A ∧
      ∀ t P, Phase.Opt (weighted w D) O (t.map serves) P → P ≤ B →
        cost (weighted w D) A t ≤ U*B := by
  classical
  let C := Quotient (clusters D O B)
  let group : I → C := Quotient.mk _
  have all : Function.Surjective group := fun c => Quotient.exists_rep c
  letI : Fintype C := Fintype.ofSurjective group all
  obtain ⟨i,j,apart⟩ := (cut_iff_components m).mp ⟨p,sep⟩
  have proper (c : C) : ∃ k, ¬ atGroup group c k := by
    by_cases eq : group i = c
    · exact ⟨j,fun e => apart (eq.trans e.symm)⟩
    exact ⟨i,eq⟩
  choose A valid price using fun c : C =>
    component m large h unit u ih O (atGroup group c) (all c) (proper c)
  let route : X → C := fun r =>
    if e : ∃ a, D (O a) r ≤ B then group e.choose else group h
  have correct (a : I) (r : X) (close : D (O a) r ≤ B) : route r = group a := by
    have e : ∃ b, D (O b) r ≤ B := ⟨a,close⟩
    rw [show route r = _ from dif_pos e]
    apply Quotient.sound
    apply Relation.EqvGen.rel
    have triangle := m.tri (O e.choose) r (O a)
    rw [m.sym r] at triangle
    linarith only [triangle,e.choose_spec,close]
  refine ⟨parallel group route A,parallel_valid group route A valid,?_⟩
  intro t P opt bound
  obtain ⟨z,path⟩ := opt.1
  have M := weighted_laws m (fun i => le_trans zero_le_one (large i))
  have limit : weighted w D O O + P ≤ B := by rwa [M.zero,zero_add]
  obtain ⟨v,total,paths⟩ := group_paths group route m large correct path limit t rfl
  rw [parallel_cost group route A m]
  apply le_trans (Finset.sum_le_sum (fun c _ => price c _ _ _ (paths c)))
  rw [← Finset.mul_sum,total]
  exact mul_le_mul_of_nonneg_left bound u

section Activation
variable [DecidableEq J]

abbrev lights (J : Type) [Fintype J] (D : X → X → ℝ) :=
  weighted (fun _ : J => 1) D

def mask (Q x : J → X) (s : Finset J) (i : J) : X := if i ∈ s then x i else Q i

theorem masked (m : Phase.DistLaws D) (Q x y : J → X) (s : Finset J) :
    lights J D (mask Q x s) (mask Q y s) ≤ lights J D x y := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i ∈ s
  · simp [mask,h]
  · simp [mask,h,m.zero,m.nn]

theorem activate (m : Phase.DistLaws D) (Q x : J → X) (s : Finset J) (i : J)
    (fresh : i ∉ s) :
    lights J D (mask Q x s) (mask Q x (insert i s)) = D (Q i) (x i) := by
  unfold lights weighted
  rw [Finset.sum_eq_single i]
  · simp [mask,fresh]
  · intro j _ hji
    simp [mask,hji,m.zero]
  · simp

/-- Simulate an arbitrary free path from prescribed initial positions.
Dormant lights wait at their initial points and pay for at most one activation each. -/
theorem relocate (m : Phase.DistLaws D) {Q x z : J → X} {L v : ℝ}
    {vs : List ((J → X) → Prop)} (path : Phase.Path (lights J D) x vs z v)
    (nonnegative : 0 ≤ L) (near : ∀ q ∈ vs, ∃ r, q = serves r ∧ ∀ i, D (Q i) r ≤ L)
    (s : Finset J) :
    ∃ y t, Phase.Path (lights J D) (mask Q x s) vs y t ∧
      t ≤ v + (↑(Fintype.card J) - ↑s.card)*L := by
  induction path generalizing s with
  | idle x =>
    have card : (s.card : ℝ) ≤ ↑(Fintype.card J) := Nat.cast_le.mpr s.card_le_univ
    exact ⟨_,0,.idle _,le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr card) nonnegative)⟩
  | @move x y z rs t _ ih =>
    obtain ⟨z',v',alt,price⟩ := ih near s
    exact ⟨_,_,.move alt,by linarith only [price,masked m Q x y s]⟩
  | @hit x z rs q t h _ ih =>
    obtain ⟨r,rfl,close⟩ := near q (by simp)
    obtain ⟨i,hi⟩ := h
    have tail := fun a (ha : a ∈ rs) => near a (List.mem_cons_of_mem _ ha)
    by_cases active : i ∈ s
    · obtain ⟨_,_,alt,price⟩ := ih tail s
      exact ⟨_,_,.hit ⟨i,by simp [mask,active,hi]⟩ alt,price⟩
    · obtain ⟨_,_,alt,price⟩ := ih tail (insert i s)
      refine ⟨_,_,.move (.hit ⟨i,by simp [mask,hi]⟩ alt),?_⟩
      rw [activate m Q x s i active,hi]
      rw [Finset.card_insert_of_not_mem active,Nat.cast_add,Nat.cast_one] at price
      linarith only [price,close i]

end Activation

section Lift
variable [DecidableEq I]

def addHeavy (O : I → X) (h : I) (e : J ≃ {i // i ≠ h}) (x : J → X) : I → X :=
  glue (· = h) (sub (· = h) O) (x ∘ e.symm)

theorem addHeavy_dist (m : Phase.DistLaws D) (h : I) (unit : ∀ i, i ≠ h → w i = 1)
    (e : J ≃ {i // i ≠ h}) (x y : J → X) :
    weighted w D (addHeavy O h e x) (addHeavy O h e y) = lights J D x y := by
  unfold addHeavy
  rw [glue_dist]
  apply Eq.trans _ (zero_add (lights J D x y))
  apply congrArg₂ (· + ·)
  · simp [weighted,m.zero]
  apply Fintype.sum_equiv e.symm
  intro i
  simp [sub,unit _ i.property]

theorem addHeavy_cost (m : Phase.DistLaws D) (h : I) (unit : ∀ i, i ≠ h → w i = 1)
    (e : J ≃ {i // i ≠ h}) (A : Strategy X (J → X)) (t : List X) :
    cost (weighted w D) (addHeavy O h e ∘ A) t = cost (lights J D) A t := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t r ih =>
    rw [cost_snoc,cost_snoc,ih]
    exact congrArg _ (addHeavy_dist m h unit e _ _)

omit [Fintype I] [Fintype J] in
theorem addHeavy_valid (h : I) (e : J ≃ {i // i ≠ h}) {A : Strategy X (J → X)}
    (valid : Valid serves (fun _ => True) (fun j => O (e j).val) A) :
    Valid serves (fun _ => True) O (addHeavy O h e ∘ A) := by
  constructor
  · funext i
    simp only [Function.comp_apply,valid.1,addHeavy,glue,sub]
    split
    · rfl
    · rw [Equiv.apply_symm_apply]
  · intro t r _
    obtain ⟨j,hj⟩ := valid.2 t r trivial
    refine ⟨(e j).val,?_⟩
    simp [addHeavy,glue,(e j).property,hj]

end Lift

/-- In the connected case park the heavy. Run the smaller unit instance on
all words. The budget is used only in the comparison with the free path. -/
theorem connected_price (m : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) (many : 2 ≤ Fintype.card I)
    (u : 0 ≤ U) (ih : Smaller I D U) (O : I → X) (β : List X → ℝ)
    (free : ∀ rs, freeCost (lights (Fin (Fintype.card I - 1)) D) serves rs (β rs))
    (hB : 0 ≤ B) (connected : ¬∃ p, Cut D O B p) :
    let n : ℝ := ↑(Fintype.card I - 1)
    ∃ A, Valid serves (fun _ => True) O A ∧
      ∀ t P, Phase.Opt (weighted w D) O (t.map serves) P → P ≤ B →
        cost (weighted w D) A t ≤ U * (n*(2*n+1)) * B + U * β t := by
  classical
  let k := Fintype.card I - 1
  letI : Nonempty (Fin k) := ⟨⟨0,by unfold k; omega⟩⟩
  let e : Fin k ≃ {i // i ≠ h} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    change Fintype.card I - 1 = Fintype.card {i // ¬ i = h}
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq])
  let Q := fun j : Fin k => O (e j).val
  let g := Classical.arbitrary (Fin k)
  have less : Fintype.card (Fin k) < Fintype.card I := by
    rw [Fintype.card_fin]
    unfold k
    omega
  have hyp := ih _ (fun _ => 1) g less (fun _ => le_rfl) (fun _ _ => rfl)
  obtain ⟨A,valid,price⟩ := path_price m u (fun _ => zero_le_one) hyp Q
  refine ⟨addHeavy O h e ∘ A,addHeavy_valid h e valid,?_⟩
  intro t P opt cap
  obtain ⟨_,path⟩ := opt.1
  obtain ⟨x,z,alt⟩ := (free t).1
  let L : ℝ := (2*(k:ℝ)+1)*B
  have nonneg : 0 ≤ L := by unfold L; positivity
  have near (q) (hq : q ∈ t.map (serves (I:=Fin k))) :
      ∃ r, q = serves r ∧ ∀ i, D (Q i) r ≤ L := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    refine ⟨r,rfl,?_⟩
    intro i
    have M := weighted_laws m (fun i => le_trans zero_le_one (large i))
    obtain ⟨y,⟨j,hj⟩,hy⟩ := OnlineDoubling.witness M path
      (r := serves r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have spot := (single_coordinate m large O y j).trans (hy.trans cap)
    rw [hj] at spot
    have rad : D (Q i) (O j) ≤ 2*(k:ℝ)*B := diameter m hB connected _ _
    unfold L
    linarith only [rad,spot,m.tri (Q i) (O j) r]
  obtain ⟨y,v,sim,costs⟩ := relocate m alt nonneg near ∅
  have start : mask Q x ∅ = Q := by funext j; simp [mask]
  rw [start] at sim
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero,Fintype.card_fin] at costs
  rw [addHeavy_cost m h unit e]
  apply le_trans (price t y v sim)
  apply le_trans (mul_le_mul_of_nonneg_left costs u)
  dsimp only [L,k]
  exact le_of_eq (by ring)

end HeavyServer

namespace Online
open HeavyServer
variable {I X : Type} [Fintype I] {D : X → X → ℝ} {w : I → ℝ} {U : ℝ}

/-- The budgeted one-heavy step of Theorem 1.2, with the same constants as
the statement of the recurrence. Both branches give online strategies. -/
theorem heavy_budget (metric : Phase.DistLaws D) (large : ∀ i, 1 ≤ w i)
    (h : I) (unit : ∀ i, i ≠ h → w i = 1) (many : 2 ≤ Fintype.card I)
    (u : 0 ≤ U) (ih : Smaller I D U) (O : I → X) (β : List X → ℝ)
    (free : ∀ rs, freeCost (weighted (fun _ : Fin (Fintype.card I - 1) => 1) D)
      serves rs (β rs)) :
    let ℓ : ℝ := ↑(Fintype.card I - 1)
    ByBudget (weighted w D) serves (fun _ => True) O β (U * (ℓ*(2*ℓ+1))) U := by
  intro ℓ B hB
  by_cases sep : ∃ p, Cut D O B p
  · obtain ⟨p,cut⟩ := sep
    obtain ⟨A,va,price⟩ := disconnected metric large h unit u ih p cut
    refine ⟨A,⟨va.1,fun t r _ => va.2 t r trivial⟩,?_⟩
    intro t _ P opt cap
    obtain ⟨x,y,path⟩ := (free t).1
    have M := weighted_laws metric (fun _ : Fin (Fintype.card I - 1) => zero_le_one)
    have nn := (M.nn x y).trans (path.direct M)
    have one : 1 ≤ ℓ := by
      unfold ℓ
      exact_mod_cast (by omega : 1 ≤ Fintype.card I - 1)
    have factor : 1 ≤ ℓ*(2*ℓ+1) := one_le_mul_of_one_le_of_one_le one (by linarith)
    exact (price t P opt cap).trans ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right u factor) hB.le).trans (le_add_of_nonneg_right (mul_nonneg u nn)))
  · obtain ⟨A,va,price⟩ := connected_price metric large h unit many u ih O β free hB.le sep
    exact ⟨A,⟨va.1,fun t r _ => va.2 t r trivial⟩,fun t _ => price t⟩

end Online
