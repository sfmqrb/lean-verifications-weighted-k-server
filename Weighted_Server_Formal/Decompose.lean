import Circulation

/-! Integral path decomposition after removing the z-to-s arcs.
The list of paths covers the whole forward flow, with multiplicity.
Every copy is thus paid for at most once. -/
namespace IntegralFlow
open Lower

variable {V : Type}
inductive Route : V → V → List (Arc V) → Prop
  | stop (t : V) : Route t t []
  | step {s x t : V} {r : List (Arc V)} :
      Route x t r → Route s t ((s,x)::r)

def Net (g : List (Arc V)) (s t : V) (n : Nat) : Prop :=
  ∀ p, capacity g p + n * one p t = capacity g (complement p) + n * one p s

/-- One of n+1 paths is under construction and has reached x. -/
def Part (g : List (Arc V)) (s t x : V) (n : Nat) : Prop :=
  ∀ p, capacity g p + (n+1) * one p t =
    capacity g (complement p) + n * one p s + one p x

private theorem find_arc {g : List (Arc V)} {s t x : V} {n : Nat}
    (balance : Part g s t x n) (ne : x ≠ t) :
    ∃ y rest, g.Perm ((x,y)::rest) := by
  classical
  let p := fun a => decide (a = x)
  have eq := balance p
  have a : one p t = 0 := by simp [one,p,Ne.symm ne]
  have b : one p x = 1 := by simp [one,p]
  rw [a,b] at eq
  have pos : 0 < capacity g p := by omega
  obtain ⟨⟨u,y⟩,mem,h⟩ := List.countP_pos_iff.mp pos
  have e : u = x := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  subst u
  exact ⟨y,_,List.perm_cons_erase mem⟩

private theorem remove_arc {g rest : List (Arc V)} {s t x y : V} {n : Nat}
    (balance : Part g s t x n) (perm : g.Perm ((x,y)::rest)) :
    Part rest s t y n := by
  intro p
  have diff : capacity g p + capacity rest (complement p) + one p y =
      capacity g (complement p) + capacity rest p + one p x := by
    unfold capacity
    rw [perm.countP_eq,perm.countP_eq (fun e => leaves (complement p) e.fst e.snd)]
    cases hx : p x <;> cases hy : p y <;>
      simp [List.countP_cons, leaves, complement, hx, hy, one] <;> omega
  have hb := balance p
  omega

theorem take_path {g : List (Arc V)} {s t x : V} {n : Nat} (balance : Part g s t x n) :
    ∃ path rest, Route x t path ∧ g.Perm (path ++ rest) ∧ Net rest s t n := by
  induction g using (measure (fun g : List (Arc V) => g.length) |>.wf).induction generalizing x with
  | h g ih =>
    by_cases done : x = t
    · subst x
      refine ⟨[], g, Route.stop t, List.Perm.refl _, ?_⟩
      intro p
      have eq := balance p
      rw [Nat.succ_mul] at eq
      omega
    obtain ⟨y, rest, hp⟩ := find_arc balance done
    have lt : rest.length < g.length := by rw [hp.length_eq]; simp
    obtain ⟨path, r, route, perm, bal⟩ := ih rest lt (remove_arc balance hp)
    exact ⟨(x,y)::path, r, Route.step route, hp.trans (perm.cons _), bal⟩

def Forward (rank : V → Nat) (g : List (Arc V)) : Prop :=
  ∀ e ∈ g, rank e.1 < rank e.2

private theorem no_cycle {g : List (Arc V)} {s t : V} {rank : V → Nat}
    (order : Forward rank g) (balance : Net g s t 0) : g = [] := by
  cases g with
  | nil => rfl
  | cons e es =>
    let p := fun x => decide (rank x ≤ rank e.1)
    have le : 0 < capacity (e::es) p := by
      refine List.countP_pos_iff.mpr ⟨e,by simp,?_⟩
      have h := order e (by simp)
      simp [leaves,p,h]
    have ge : capacity (e::es) (complement p) = 0 := by
      apply List.countP_eq_zero.mpr
      intro f hf
      have h := order f hf
      simp [leaves,complement,p]
      omega
    have he := balance p
    omega

theorem decompose {g : List (Arc V)} {s t : V} {n : Nat} {rank : V → Nat}
    (order : Forward rank g) (balance : Net g s t n) :
    ∃ paths : List (List (Arc V)), paths.length = n ∧ g.Perm paths.flatten ∧
      ∀ path ∈ paths, Route s t path := by
  induction n generalizing g with
  | zero =>
    have eq := no_cycle order balance
    exact ⟨[],rfl,eq ▸ List.Perm.rfl,by simp⟩
  | succ n ih =>
    have start : Part g s t s n := by
      intro p
      have h := balance p
      rw [Nat.succ_mul n (one p s)] at h
      omega
    obtain ⟨path,rest,route,perm,bal⟩ := take_path start
    have ongoing : Forward rank rest :=
      fun e he => order e (perm.mem_iff.mpr (List.mem_append_right _ he))
    obtain ⟨paths,hp,hperm,legal⟩ := ih ongoing bal
    refine ⟨path::paths, by simp [hp], ?_, ?_⟩
    · rw [List.flatten_cons]
      exact perm.trans (hperm.append_left _)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact route
      · exact legal r h

theorem circulation_paths {g : List (Arc V)} {s t : V} {n : Nat} {rank : V → Nat}
    (order : Forward rank g)
    (balance : ∀ p, capacity (g ++ List.replicate n (t,s)) p =
      capacity (g ++ List.replicate n (t,s)) (complement p)) :
    ∃ paths : List (List (Arc V)), paths.length = n ∧ g.Perm paths.flatten ∧
      ∀ path ∈ paths, Route s t path := by
  apply decompose order
  intro p
  have h := balance p
  rw [cap_add,cap_add] at h
  cases hs : p s <;> cases ht : p t <;>
    simp [capacity,leaves,complement,one,hs,ht,List.countP_replicate] at h ⊢ <;> omega


/-- Lower-bound cuts directly yield a cover by at most k routes, each
mandatory copy used exactly once and each optional copy at most once. -/
theorem path_cover (fixed free : List (Arc V)) (s t : V) (k : Nat) (rank : V → Nat)
    (endpoints : rank s ≤ rank t) (dag : Forward rank (fixed ++ free))
    (cuts : ∀ p, capacity fixed p ≤
      capacity (fixed ++ (free ++ List.replicate k (t,s))) (complement p)) :
    ∃ used unused : List (Arc V), ∃ paths : List (List (Arc V)), free.Perm (used ++ unused) ∧ paths.length ≤ k ∧
      (fixed ++ used).Perm paths.flatten ∧ ∀ path ∈ paths, Route s t path := by
  obtain ⟨chosen,other,perm,balance⟩ := circulation fixed _ cuts
  let f := fun e : Arc V => decide (rank e.1 < rank e.2)
  let b := fun e => !f e
  have hff : free.filter f = free :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true (dag e (List.mem_append_right _ he)))
  have hfb : free.filter b = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have h := dag e (List.mem_append_right fixed he)
    simp [b,f,h]
  have hs : f (t,s) = false := decide_eq_false (Nat.not_lt.mpr endpoints)
  have choose := perm.filter f
  rw [List.filter_append, hff, List.filter_replicate,hs,if_neg (by decide),List.append_nil,
    List.filter_append] at choose
  have backwards := perm.filter b
  have byes : b (t,s) = true := by simp [b,hs]
  rw [List.filter_append,hfb,List.filter_replicate,byes,if_pos rfl,List.nil_append,
    List.filter_append] at backwards
  have nb := backwards.length_eq
  rw [List.length_replicate,List.length_append] at nb
  have same : chosen.filter b = List.replicate (chosen.filter b).length (t,s) := by
    apply List.eq_replicate_iff.mpr
    exact ⟨rfl,fun e he => (List.mem_replicate.mp
      (backwards.mem_iff.mpr (List.mem_append_left _ he))).2⟩
  have forward : Forward rank (fixed ++ chosen.filter f) := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact dag e (List.mem_append_left _ h)
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  have reord : (fixed ++ chosen.filter f ++ List.replicate (chosen.filter b).length (t,s)).Perm
       (fixed ++ chosen) := by
    rw [←same,List.append_assoc]
    exact (List.filter_append_perm f chosen).append_left _
  have bal : ∀ p, capacity (fixed ++ chosen.filter f ++ List.replicate (chosen.filter b).length (t,s)) p =
      capacity (fixed ++ chosen.filter f ++ List.replicate (chosen.filter b).length (t,s)) (complement p) := by
    intro p
    exact Eq.trans (reord.countP_eq _) ((balance p).trans (reord.countP_eq _).symm)
  obtain ⟨paths, count, eq, ok⟩ := circulation_paths forward bal
  exact ⟨_,_,paths,choose,by omega,eq,ok⟩

end IntegralFlow
