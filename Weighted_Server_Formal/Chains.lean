import Std

/-!
Width two and the time-chain reduction. Everything in this file is proved
for arbitrary finite lists of natural time indices. Relations are reflexive
and oriented forward in time. No graph or order theorems are assumed.
-/
namespace ServerChains

abbrev Rel := Nat → Nat → Prop

structure Chron (R : Rel) : Prop where
  refl : ∀ x, R x x
  time : ∀ {x y}, R x y → x ≤ y
  trans : ∀ {x y z}, R x y → R y z → R x z

def Comp (R : Rel) (x y : Nat) := R x y ∨ R y x

theorem flip {R : Rel} {x y : Nat} (h : Comp R x y) : Comp R y x := h.symm

theorem orient {R : Rel} (r : Chron R) {x y : Nat} (xy : x ≤ y)
    (h : Comp R x y) : R x y := by
  rcases h with e|e
  · exact e
  · rw [Nat.le_antisymm xy (r.time e)]
    exact r.refl _

def Narrow (R : Rel) (S : List Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ Comp R x y → Comp R x z ∨ Comp R y z

def Col (R : Rel) (S : List Nat) (f : Nat → Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → Comp R x y

private theorem extreme {S : List Nat} {P : Nat → Prop} (has : ∃ t ∈ S, P t)
    (val : Nat → Nat) : ∃ x ∈ S, P x ∧ ∀ y ∈ S, P y → val y ≤ val x := by
  classical
  induction S with
  | nil => simp at has
  | cons a t ih =>
    by_cases h : ∃ b ∈ t, P b
    · obtain ⟨x,hx,px,hi⟩ := ih h
      by_cases hp : P a ∧ val x < val a
      · refine ⟨a,by simp,hp.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Nat.le_refl _
        · exact Nat.le_trans (hi _ hy py) (Nat.le_of_lt hp.2)
      · refine ⟨x,by simp [hx],px,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Nat.le_of_not_lt (fun lt => hp ⟨py,lt⟩)
        · exact hi _ hy py
    · have sub : ∀ y ∈ a::t, P y → y = a := by
        intro y hy py
        exact (List.mem_cons.mp hy).resolve_right (fun hy => h ⟨y,hy,py⟩)
      obtain ⟨b,hb,pb⟩ := has
      refine ⟨b,hb,pb,?_⟩
      intro y hy py
      rw [sub y hy py, sub b hb pb]
      exact Nat.le_refl _

private theorem ends {S : List Nat} {R : Rel} (r : Chron R) (ne : S ≠ []) :
    ∃ p ∈ S, ∃ q ∈ S, R p q ∧ (∀ x ∈ S, R x p → x = p) ∧
      (∀ x ∈ S, R q x → x = q) := by
  have someElem : ∃ x ∈ S, True := by
    cases S with
    | nil => contradiction
    | cons a t => exact ⟨a,by simp,trivial⟩
  obtain ⟨m,hm,_,mx⟩ := extreme someElem id
  obtain ⟨p,hp,_,mi⟩ := extreme someElem (fun i => m-i)
  obtain ⟨q,hq,rpq,top⟩ := extreme (S:=S) (P:=R p) ⟨p,hp,r.refl _⟩ id
  refine ⟨p,hp,q,hq,rpq,?_,?_⟩
  · intro x hx e
    have a := mx p hp trivial
    have b := mi x hx trivial
    have c := r.time e
    simp only [id_eq] at a b
    omega
  · intro x hx e
    exact Nat.le_antisymm (top x hx (r.trans rpq e)) (r.time e)

private theorem rescale {R : Rel} {S : List Nat} {f : Nat → Bool}
    (hf : Col R S f) (a : Nat) :
    ∃ g, Col R S g ∧ g a = true := by
  cases h : f a with
  | true => exact ⟨f,hf,h⟩
  | false =>
    refine ⟨fun x => !(f x), ?_, by simp [h]⟩
    intro x hx y hy eq
    apply hf x hx y hy
    simpa using eq

/-- The width-two instance of Dilworth. Split across a maximal antichain
of size two, or put an extreme comparable pair into its own chain. -/
theorem split_two {R : Rel} (r : Chron R) (S : List Nat) (hw : Narrow R S) :
    ∃ f, Col R S f := by
  classical
  induction S using (measure (fun l : List Nat => l.length) |>.wf).induction with
  | h S ih =>
    by_cases nil : S = []
    · subst S; exact ⟨fun _ => false, by simp [Col]⟩
    obtain ⟨p,hp,q,hq,pq,bot,top⟩ := ends r nil
    let middle := fun x => x ≠ p ∧ x ≠ q
    by_cases pair : ∃ a ∈ S, ∃ b ∈ S, middle a ∧ middle b ∧ ¬ Comp R a b
    · obtain ⟨a,ha,b,hb,ma,mb,inc⟩ := pair
      let low := fun x => R x a ∨ R x b
      let high := fun x => R a x ∨ R b x
      have both : ∀ x ∈ S, low x ∨ high x := by
        intro x hx
        rcases hw a ha b hb x hx inc with (ax|xa)|(bx|xb)
        · exact Or.inr (Or.inl ax)
        · exact Or.inl (Or.inl xa)
        · exact Or.inr (Or.inr bx)
        · exact Or.inl (Or.inr xb)
      have properL : ¬low q := fun h => h.elim (fun e => ma.2 (top a ha e)) (fun e => mb.2 (top b hb e))
      have properH : ¬high p := fun h => h.elim (fun e => ma.1 (bot a ha e)) (fun e => mb.1 (bot b hb e))
      have get (P : Nat → Prop) (proper : ∃ x ∈ S, ¬ P x) :
          ∃ f : Nat → Bool, (∀ x ∈ S, P x → ∀ y ∈ S, P y → f x = f y → Comp R x y) ∧ f a = true := by
        have smaller : (S.filter (fun x => decide (P x))).length < S.length := by
          obtain ⟨x,hx,h⟩ := proper
          exact List.length_filter_lt_length_iff_exists.mpr ⟨x,hx, by simpa⟩
        obtain ⟨f,hf⟩ := ih _ smaller (by
          intro x hx y hy z hz
          exact hw _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1 _ (List.mem_filter.mp hz).1)
        obtain ⟨g,hg,ha'⟩ := rescale hf a
        refine ⟨g,?_,ha'⟩
        intro x hx px y hy py
        exact hg x (by simp [hx,px]) y (by simp [hy,py])
      obtain ⟨l,hl,la⟩ := get low ⟨q,hq,properL⟩
      obtain ⟨u,hu,ua⟩ := get high ⟨p,hp,properH⟩
      have lb : l b = false := by
        cases e : l b
        · rfl
        · exact False.elim (inc (hl a ha (Or.inl (r.refl a)) b hb (Or.inr (r.refl b)) (la.trans e.symm)))
      have ub : u b = false := by
        cases e : u b
        · rfl
        · exact False.elim (inc (hu a ha (Or.inl (r.refl a)) b hb (Or.inr (r.refl b)) (ua.trans e.symm)))
      have cross : ∀ x ∈ S, ∀ y ∈ S, low x → high y → l x = u y → Comp R x y := by
        intro x hx y hy lx hy' eq
        cases color : l x
        · have xb := hl x hx lx b hb (Or.inr (r.refl _)) (color.trans lb.symm)
          have by' := hu b hb (Or.inr (r.refl _)) y hy hy' ((ub.trans color.symm).trans eq)
          have xb' : R x b := by
            rcases lx with xa|e
            · exact xb.resolve_right (fun bx => inc (Or.inr (r.trans bx xa)))
            · exact e
          have by'' : R b y := by
            rcases hy' with ay|e
            · exact by'.resolve_right (fun yb => inc (Or.inl (r.trans ay yb)))
            · exact e
          exact Or.inl (r.trans xb' by'')
        · have xa := hl x hx lx a ha (Or.inl (r.refl _)) (color.trans la.symm)
          have ay := hu a ha (Or.inl (r.refl _)) y hy hy' ((ua.trans color.symm).trans eq)
          have xa' : R x a := by
            rcases lx with e|xb
            · exact e
            · exact xa.resolve_right (fun ax => inc (Or.inl (r.trans ax xb)))
          have ay' : R a y := by
            rcases hy' with e|by'
            · exact e
            · exact ay.resolve_right (fun ya => inc (Or.inr (r.trans by' ya)))
          exact Or.inl (r.trans xa' ay')
      refine ⟨fun x => if low x then l x else u x, ?_⟩
      intro x hx y hy eq
      dsimp only at eq
      split at eq <;> split at eq
      · exact hl x hx (by assumption) y hy (by assumption) eq
      · exact cross x hx y hy (by assumption) ((both y hy).resolve_left (by assumption)) eq
      · exact flip (cross y hy x hx (by assumption) ((both x hx).resolve_left (by assumption)) eq.symm)
      · exact hu x hx ((both x hx).resolve_left (by assumption)) y hy
          ((both y hy).resolve_left (by assumption)) eq
    · refine ⟨fun x => decide (middle x),?_⟩
      intro x hx y hy eq
      by_cases mx : middle x
      · have my : middle y := of_decide_eq_true (eq.symm.trans (decide_eq_true mx))
        exact Classical.byContradiction (fun h => pair ⟨x,hx,y,hy,mx,my,h⟩)
      · have my : ¬middle y := fun h => mx (of_decide_eq_true (eq.trans (decide_eq_true h)))
        have e : x = p ∨ x = q := by unfold middle at mx; omega
        have e' : y = p ∨ y = q := by unfold middle at my; omega
        rcases e with rfl|rfl <;> rcases e' with rfl|rfl <;>
          first | exact Or.inl (r.refl _) | exact Or.inl pq | exact Or.inr pq

end ServerChains
