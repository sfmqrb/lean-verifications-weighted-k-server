import Std

/-!
A finite directed multigraph is a list of arcs, one copy per capacity unit.
Each tagged arc carries its original directed endpoints and one bit. A true
bit means the arc is used by the integral flow, hence reversed in the
residual graph. Keeping the multiset of original arcs fixed enforces every
capacity, including parallel arcs. All cut predicates mark the source side.
-/
namespace IntegralFlow

variable {V : Type}
abbrev Arc (V : Type) := V × V
abbrev Tagged (V : Type) := Arc V × Bool
abbrev Graph (V : Type) := List (Tagged V)
abbrev Cut (V : Type) := V → Bool

def start (e : Tagged V) := if e.2 then e.1.2 else e.1.1
def finish (e : Tagged V) := if e.2 then e.1.1 else e.1.2
def rev (e : Tagged V) : Tagged V := (e.1, !e.2)

def leaves (p : Cut V) (x y : V) := p x && !p y

def capacity (g : List (Arc V)) (p : Cut V) :=
  g.countP (fun e => leaves p e.1 e.2)

def residual (g : Graph V) (p : Cut V) :=
  g.countP (fun e => leaves p (start e) (finish e))

def one (p : Cut V) (x : V) : Nat := (p x).toNat

def Gain (g h : Graph V) (s t : V) (n : Nat) : Prop :=
  (g.map Prod.fst).Perm (h.map Prod.fst) ∧
    ∀ p, residual g p + n * one p t = residual h p + n * one p s

private theorem flip_gain (e : Tagged V) (h : Graph V) :
    Gain (e :: h) (rev e :: h) (start e) (finish e) 1 := by
  refine ⟨List.Perm.refl _, ?_⟩
  intro p
  obtain ⟨⟨x,y⟩, b⟩ := e
  cases b <;> cases hx : p x <;> cases hy : p y <;>
    simp [residual, List.countP_cons, leaves, start, finish, rev, one, hx, hy]

private theorem split_member {α : Type} {a : α} {l : List α} (ha : a ∈ l) :
    ∃ rest, l.Perm (a :: rest) ∧ ∀ b ∈ l, b ≠ a → b ∈ rest := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase ha, fun _ hb ne => (List.mem_erase_of_ne ne).mpr hb⟩

theorem flip_one (e : Tagged V) (h : Graph V) (he : e ∈ h) :
    ∃ h', Gain h h' (start e) (finish e) 1 ∧
      ∀ f ∈ h, f ≠ e → f ∈ h' := by
  classical
  obtain ⟨h', hp, keep⟩ := split_member he
  obtain ⟨h₁,h₂⟩ := flip_gain e h'
  refine ⟨rev e :: h', ⟨(hp.map _).trans h₁, ?_⟩, ?_⟩
  · intro p
    unfold residual
    rw [hp.countP_eq]
    exact h₂ p
  · intro f hf hne
    exact List.mem_cons_of_mem _ (keep f hf hne)

inductive Reach (g : Graph V) (s : V) : V → Prop
  | here : Reach g s s
  | step {e : Tagged V} : e ∈ g → Reach g s (start e) → Reach g s (finish e)

/-- Inductively construct augmentations to every vertex visited on a walk.
A new endpoint has no previously reversed incoming arc. A repeated endpoint
already has a certified augmentation, so cycles cause no difficulty. -/
private theorem reachable_set {g : Graph V} {s t : V} (hit : Reach g s t) :
    ∃ seen : V → Prop, seen t ∧ ∀ x, seen x →
      ∃ h, Gain g h s x 1 ∧ ∀ f ∈ g, ¬seen (finish f) → f ∈ h := by
  classical
  induction hit with
  | here =>
    refine ⟨fun x => x = s, rfl, ?_⟩
    intro x hx
    change x = s at hx
    subst x
    exact ⟨g, ⟨List.Perm.rfl, fun p => rfl⟩, fun _ hf _ => hf⟩
  | @step e he _ ih =>
    obtain ⟨seen, hx, cert⟩ := ih
    by_cases yes : seen (finish e)
    · exact ⟨seen,yes,cert⟩
    refine ⟨fun x => seen x ∨ x = finish e, Or.inr rfl, ?_⟩
    intro x hv
    rcases hv with hold | hnew
    · obtain ⟨h,hg,stable⟩ := cert x hold
      exact ⟨h,hg,fun f hf hn => stable f hf (fun h => hn (Or.inl h))⟩
    · subst x
      obtain ⟨h,hg,stable⟩ := cert _ hx
      obtain ⟨h',hg',stable'⟩ := flip_one e h (stable e he yes)
      refine ⟨h',⟨hg.1.trans hg'.1, ?_⟩, ?_⟩
      · intro p
        have e1 := hg.2 p
        have e2 := hg'.2 p
        omega
      · intro f hf hn
        exact stable' f (stable f hf (fun h => hn (Or.inl h)))
          (fun h => hn (Or.inr (congrArg finish h)))

/-- Positive residual capacity across every s-t cut yields an augmentation. -/
theorem augment {g : Graph V} {s t : V}
    (cuts : ∀ p : Cut V, p s = true → p t = false → 0 < residual g p) :
    ∃ h, Gain g h s t 1 := by
  classical
  by_cases yes : Reach g s t
  · obtain ⟨seen,ht,all⟩ := reachable_set yes
    obtain ⟨h,hg,_⟩ := all _ ht
    exact ⟨h,hg⟩
  · let p := fun x => decide (Reach g s x)
    have hs : p s = true := decide_eq_true Reach.here
    have ht : p t = false := decide_eq_false yes
    have h0 : residual g p = 0 := by
      apply List.countP_eq_zero.mpr
      intro e he
      simp only [leaves, Bool.and_eq_true, Bool.not_eq_true', p, decide_eq_true_eq,
        decide_eq_false_iff_not]
      exact fun h => h.2 (Reach.step he h.1)
    exact False.elim ((Nat.ne_of_gt (cuts p hs ht)) h0)

theorem push {g : Graph V} {s t : V} (n : Nat)
    (cuts : ∀ p : Cut V, p s = true → p t = false → n ≤ residual g p) :
    ∃ h, Gain g h s t n := by
  induction n generalizing g with
  | zero => exact ⟨g, List.Perm.rfl, by simp⟩
  | succ n ih =>
    obtain ⟨h,hg⟩ := augment (g:=g) (s:=s) (t:=t)
      (fun p hs ht => Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) (cuts p hs ht))
    have next : ∀ p : Cut V, p s = true → p t = false → n ≤ residual h p := by
      intro p hs ht
      have eq := hg.2 p
      have low := cuts p hs ht
      simp only [one, hs, ht, Bool.toNat_true, Bool.toNat_false] at eq
      omega
    obtain ⟨h',hh⟩ := ih next
    refine ⟨h',hg.1.trans hh.1,?_⟩
    intro p
    have e1 := hg.2 p
    have e2 := hh.2 p
    simp only [Nat.succ_mul]
    omega


def selected (g : Graph V) (b : Bool) :=
  (g.filter (fun e => e.2 == b)).map Prod.fst

theorem partition (g : Graph V) :
    (g.map Prod.fst).Perm (selected g true ++ selected g false) := by
  induction g with
  | nil => exact List.Perm.rfl
  | cons e g ih =>
    cases hb : e.2 with
    | true =>
      simp [selected, hb] at ih ⊢
      exact ih
    | false =>
      simp [selected, hb] at ih ⊢
      exact List.perm_cons_append_cons _ ih

def complement (p : Cut V) : Cut V := fun x => !p x

/-- The residual capacity difference is precisely the net outward flow. -/
theorem residual_balance (g : Graph V) (p : Cut V) :
    residual g p + capacity (selected g true) p =
      capacity (g.map Prod.fst) p + capacity (selected g true) (complement p) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨⟨x,y⟩,b⟩ := e
    unfold residual selected capacity at *
    cases b <;> cases hx : p x <;> cases hy : p y <;>
      simp [List.countP_cons, leaves, start, finish, complement, hx, hy] at * <;>
      omega

def initial (arcs : List (Arc V)) : Graph V := arcs.map (fun a => (a,false))

theorem initial_original (arcs : List (Arc V)) :
    (initial arcs).map Prod.fst = arcs := by
  simp [initial, Function.comp_def]

theorem initial_residual (arcs : List (Arc V)) (p : Cut V) :
    residual (initial arcs) p = capacity arcs p := by
  induction arcs with
  | nil => rfl
  | cons a arcs ih =>
    simp only [initial, residual, capacity, List.map_cons, List.countP_cons, start, finish,
      Bool.false_eq_true, ↓reduceIte] at *
    rw [ih]

/-- The integral flow is an explicitly selected submultiset, and its net
outward flow across EVERY vertex set equals n times the source/sink imbalance.
Singleton cuts in particular give the conservation equations at all vertices. -/
def IsFlow (arcs used : List (Arc V)) (s t : V) (n : Nat) : Prop :=
  (∃ unused, arcs.Perm (used ++ unused)) ∧
    ∀ p, capacity used p + n * one p t = capacity used (complement p) + n * one p s

/-- Integral max-flow/min-cut. The graph is finite but the ambient vertex
type may be arbitrary. No assumption about flows or optimization oracles. -/
theorem integral_flow (arcs : List (Arc V)) (s t : V) (n : Nat)
    (cuts : ∀ p : Cut V, p s = true → p t = false → n ≤ capacity arcs p) :
    ∃ used, IsFlow arcs used s t n := by
  have low : ∀ p : Cut V, p s = true → p t = false → n ≤ residual (initial arcs) p := by
    intro p hs ht
    rw [initial_residual]
    exact cuts p hs ht
  obtain ⟨g,hperm,hgain⟩ := push n low
  rw [initial_original] at hperm
  refine ⟨selected g true, ⟨selected g false,hperm.trans (partition g)⟩,?_⟩
  intro p
  have gain := hgain p
  have bal := residual_balance g p
  have eq : capacity arcs p = capacity (g.map Prod.fst) p := hperm.countP_eq _
  rw [initial_residual,eq] at gain
  omega

end IntegralFlow
