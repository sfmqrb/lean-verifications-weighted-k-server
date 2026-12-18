import Gain

/-!
Paths are sequences of moves and zero-cost service events. Intermediate
moves and a last move to a prescribed endpoint are allowed. This proves
the optimal-path splitting premise of Phase.refusal_gain from the
definitions of optimality and attainment, for any pair of request words.
-/
namespace Phase
open Cost
variable {S C : Type} [Cost C] {d : S → S → C}

inductive Path (d : S → S → C) : S → List (S → Prop) → S → C → Prop where
  | idle (x : S) : Path d x [] x 0
  | move {x y z : S} {rs : List (S → Prop)} {u : C} :
      Path d y rs z u → Path d x rs z (d x y + u)
  | hit {x z : S} {rs : List (S → Prop)} {r : S → Prop} {u : C} :
      r x → Path d x rs z u → Path d x (r::rs) z u

variable {x y z : S} {t u : C} {rs ts : List (S → Prop)}
theorem Path.join (a : Path d x rs y t) (b : Path d y ts z u) :
    Path d x (rs++ts) z (t+u) := by
  induction a with
  | idle => simpa only [List.nil_append,zero_add] using b
  | move _ ih => rw [assoc];exact Path.move (ih b)
  | hit r _ ih => exact Path.hit r (ih b)

theorem Path.direct (m : DistLaws d) (h : Path d x rs y t) : d x y ≤ t := by
  induction h with
  | idle => rw [m.zero]; exact refl _
  | @move x y z _ _ _ ih => exact Cost.trans (m.tri x y z) (add_le (refl _) ih)
  | hit _ _ ih => exact ih

theorem Path.split_aux (a : Path d x rs z t) (us vs : List (S → Prop)) (eq : rs = us++vs) :
    ∃ y p q, Path d x us y p ∧ Path d y vs z q ∧ p+q=t := by
  induction a generalizing us with
  | idle x =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨x,0,0,.idle x,.idle x,zero_add _⟩
  | @move x y z rs t h ih =>
    obtain ⟨v,p,q,a,b,e⟩ := ih us eq
    exact ⟨v,_,q,.move a,b,by rw [assoc,e]⟩
  | @hit x z rs r u h a ih =>
    cases us with
    | nil =>
      rw [List.nil_append] at eq
      subst vs
      exact ⟨x,0,u,.idle x,.hit h a,zero_add _⟩
    | cons j js =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨v,p,q,w,b,c⟩ := ih js e
      exact ⟨v,p,q,.hit h w,b,c⟩

def Work (d : S → S → C) (O : S) (rs : List (S → Prop)) (f : S → C) :=
  ∀ s, Path d O rs s (f s) ∧ ∀ v, Path d O rs s v → f s ≤ v

def FreeWork (d : S → S → C) (rs : List (S → Prop)) (w : S → C) :=
  ∀ s, (∃ y, Path d y rs s (w s)) ∧ ∀ y v, Path d y rs s v → w s ≤ v

def Opt (d : S → S → C) (O : S) (rs : List (S → Prop)) (P : C) :=
  (∃ s, Path d O rs s P) ∧ ∀ s v, Path d O rs s v → P ≤ v

variable {f g w : S → C} {O start : S} {P : C}

theorem splitPath (m : DistLaws d) (anti : ∀ a b : C, a ≤ b → b ≤ a → a = b)
    (pref : Work d O rs f) (full : Work d O (rs++ts) g)
    (free : FreeWork d ts w) (opt : Opt d start ts P) :
    ∀ s, ∃ z u, f z + u = g s ∧ d s z ≤ u ∧ w s ≤ u ∧ P ≤ d z start + u := by
  intro s
  obtain ⟨a,minimum⟩ := full s
  obtain ⟨z,p,u,hp,hu,e⟩ := a.split_aux rs ts rfl
  refine ⟨z,u,anti _ _ ?_ (minimum _ ((pref z).1.join hu)),?_,(free s).2 _ _ hu,?_⟩
  · rw [← e]
    exact add_le ((pref z).2 _ hp) (refl _)
  · rw [m.sym];exact hu.direct m
  · rw [m.sym];exact opt.2 s _ (Path.move (x:=start) hu)

/-- Cost of the work-function detour used to pay for the jump. -/
theorem detour (m : DistLaws d) (pref : Work d O rs f) (full : Work d O (rs++ts) g)
    (opt : Opt d start ts P) (b : S) :
    g b ≤ f start + (P + (P + d start b)) := by
  obtain ⟨y,hy⟩ := opt.1
  have back : Path d y [] b (d y start + (d start b + 0)) := .move (.move (.idle b))
  have cand := (pref start).1.join (hy.join back)
  rw [List.append_nil,comm (d start b) 0,zero_add] at cand
  apply Cost.trans ((full b).2 _ cand)
  rw [m.sym y start]
  exact add_le (refl _) (add_le (refl _) (add_le (hy.direct m) (refl _)))

/-- Changing the starting state costs at most a direct move. -/
theorem last_cost (m : DistLaws d) {D : C} (whole : Opt d O (rs++ts) D)
    (opt : Opt d start ts P) : P ≤ D + d O start := by
  obtain ⟨s,hs⟩ := whole.1
  obtain ⟨y,p,q,hp,hq,e⟩ := hs.split_aux rs ts rfl
  apply Cost.trans (opt.2 _ _ (Path.move (x:=start) hq))
  have link := Cost.trans (m.tri start O y) (add_le (refl _) (hp.direct m))
  rw [←e,m.sym O start]
  calc
    _ ≤ d start O + p + q := add_le link (refl _)
    _ = _ := by ac_rfl

end Phase
