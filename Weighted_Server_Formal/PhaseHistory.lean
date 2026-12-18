import Trace

/-!
A stopped phase and the new start connected by its jump. The state
of the online implementation below will retain only the current start
and the suffix read since then. This inductive relation is proof data
about the already-paid cost. Appending a completed phase preserves a
certificate for the entire prefix.
-/
namespace Phase.History
open Phase.Cost

variable {C S : Type} [Cost C] {O : S} {d : S → S → C}
variable {m : Nat} {a b l c g : Scale C}

structure Key (S C : Type) where
  start : S
  pref : List (S → Prop)
  work : S → C

structure Frame (S C : Type) where
  block : List (S → Prop)
  P : C
  actual : C
  paid : C
  pos : S
  free : S → C

structure Based (d : S → S → C) (O : S) (k : Key S C) : Prop where
  work : Work d O k.pref k.work
  supports : ∃ s j, Supports k.work d s j

structure Paid (d : S → S → C) (g : Scale C) (k : Key S C) (u : Frame S C) : Prop where
  opt : Opt d k.start u.block u.P
  accepted : u.paid ≤ g u.P

structure Closed (d : S → S → C) (O : S) (l c g : Scale C) (m : Nat)
    (k : Key S C) (u : Frame S C) (next : Key S C) : Prop extends Based d O k, Paid d g k u where
  concat : next.pref = k.pref ++ u.block
  free : FreeWork d u.block u.free
  refused : g u.P ≤ u.actual
  condition : ∀ v, Independent d u.free v m →
    u.actual ≤ c (u.P + sum (fun j => u.free (v j)) m)
  movement : d k.start u.pos ≤ u.paid
  jump : ∀ x, next.work next.start + l (d u.pos next.start) ≤ next.work x + l (d u.pos x)

inductive Past (d : S → S → C) (O : S) (l c g : Scale C) (m : Nat) : Key S C → C → Prop where
  | initial {k : Key S C} : k.start = O → k.pref = [] → Past d O l c g m k 0
  | push {k next : Key S C} {u : Frame S C} {v : C} :
    Past d O l c g m k v → Closed d O l c g m k u next →
    Past d O l c g m next (v + u.paid + d u.pos next.start)

private theorem sum_eq {n : Nat} {f h : Nat → C} (e : ∀ i, i < n → f i = h i) :
    sum f n = sum h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun i hi => e i (by omega)), e n (by omega)]

/-- Indexing the inductive history includes exactly one live frame at its end. -/
private theorem Past.indexed {k : Key S C} {v : C} (past : Past d O l c g m k v)
    (live : Frame S C) :
    ∃ n : Nat, ∃ keys : Nat → Key S C, ∃ frames : Nat → Frame S C,
      (keys 0).start = O ∧ (keys 0).pref = [] ∧ keys n = k ∧ frames n = live ∧
      (∀ i, i < n → Closed d O l c g m (keys i) (frames i) (keys (i+1))) ∧
      v = sum (fun i => (frames i).paid) n + sum (fun i => d (frames i).pos (keys (i+1)).start) n := by
  induction past generalizing live with
  | @initial x hs hp =>
    exact ⟨0, fun _ => x, fun _ => live, hs, hp, rfl, rfl, fun i hi => by omega, (zero_add _).symm⟩
  | @push k next u v _ closed ih =>
    obtain ⟨n,keys,frames,first,empty,hk,hu,ok,hv⟩ := ih u
    let K := fillFrom (n+1) keys next
    let F := fillFrom (n+1) frames live
    have key (i) (hi : i ≤ n) : K i = keys i := if_pos (Nat.lt_succ_of_le hi)
    have frame (i) (hi : i ≤ n) : F i = frames i := if_pos (Nat.lt_succ_of_le hi)
    have endK : K (n+1) = next := if_neg (Nat.lt_irrefl _)
    have endF : F (n+1) = live := if_neg (Nat.lt_irrefl _)
    refine ⟨n+1,K,F,by rw [key 0 (by omega),first],by rw [key 0 (by omega),empty],endK,endF,?_,?_⟩
    · intro i hi
      rw [key i (by omega), frame i (by omega)]
      by_cases he : i = n
      · rw [he,hk,hu,endK]
        exact closed
      · rw [key (i+1) (by omega)]
        exact ok i (by omega)
    · have p : sum (fun i => (F i).paid) n = sum (fun i => (frames i).paid) n :=
        sum_eq fun i hi => by rw [frame i (by omega)]
      have j : sum (fun i => d (F i).pos (K (i+1)).start) n =
          sum (fun i => d (frames i).pos (keys (i+1)).start) n :=
        sum_eq fun i hi => by rw [frame i (by omega),key (i+1) hi]
      rw [sum, sum, p, j, hv, frame n (by omega), hu, endK]
      ac_rfl

theorem Past.bound {k : Key S C} {v : C} {live : Frame S C}
    (past : Past d O l c g m k v) (based : Based d O k) (paid : Paid d g k live)
    (laws : Laws a b l) (metric : DistLaws d)
    (anti : ∀ x y : C, x ≤ y → y ≤ x → x = y)
    (hm : 2 ≤ m)
    {D U J R : C}
    (positive : ∀ x y, c x ≤ c y → x ≤ y)
    (commutes : ∀ x, b (c x) = c (b x))
    (parameter : ∀ x, g x + c (l x) = c x + b (g x))
    (pos : ∀ x y, l x ≤ l y → x ≤ y)
    (contract : ∀ x y, x + twice (l y) ≤ y + twice (l x) → x ≤ y)
    (budget : a.iter (m-1) (l U) = D)
    (jumpBound : l J = twice U + g U)
    (target : R = twice (c D) + twice (l R))
    (whole : Opt d O (k.pref ++ live.block) D) :
    v + live.paid ≤ g U + J + R := by
  obtain ⟨n,keys,frames,first,empty,hk,hu,ok,hv⟩ := past.indexed live
  have all (i) (hi : i ≤ n) : Based d O (keys i) ∧ Paid d g (keys i) (frames i) := by
    by_cases he : i = n
    · rw [he,hk,hu]; exact ⟨based,paid⟩
    · have cl := ok i (by omega)
      exact ⟨cl.toBased,cl.toPaid⟩
  have wh : Opt d O ((keys n).pref ++ (frames n).block) D := by rw [hk,hu];exact whole
  rw [hv,←hu]
  exact strict_trace (n:=n) (start:=fun i => (keys i).start) (before:=fun i => (frames i).pos)
    (w:=fun i => (frames i).free) (f:=fun i => (keys i).work)
    (P:=fun i => (frames i).P) (actual:=fun i => (frames i).actual) (copied:=fun i => (frames i).paid)
    (pref:=fun i => (keys i).pref) (block:=fun i => (frames i).block)
    laws metric anti hm positive commutes parameter pos contract budget jumpBound target first empty
    (fun i hi => (ok i hi).concat) wh (fun i hi => (all i hi).1.work)
    (fun i hi => (ok i hi).free) (fun i hi => (all i hi).2.opt)
    (fun i hi => (all i hi).1.supports) (fun i hi => (ok i hi).refused)
    (fun i hi => (ok i hi).condition) (fun i hi => (all i hi).2.accepted)
    (fun i hi => (ok i hi).movement) (fun i hi => (ok i hi).jump)

end Phase.History
