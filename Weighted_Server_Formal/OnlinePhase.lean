import Model
import PhaseHistory

/-!
Online realization of the strict Sitters--Stougie transformation. A copy
is restarted only after rejecting its proposed move. A restart uses the
work function of the entire prefix from the original initial state. This
module constructs one strategy on all prefixes from the local validity,
support and performance assumptions of Section 2.
-/
noncomputable section
namespace Online
open Phase
open Phase.History (Key Frame Based Paid Past)
variable {S R : Type} {d : S → S → ℝ} {hit : R → S → Prop} {ok : List R → Prop}
variable {m : Nat} {a b l c gamma : Phase.Scale ℝ}

namespace Restart

/-- A memoryful online step may prescribe the updated memory as well as
the new service state. The single transition function is fixed on all
(prefix, request, current memory) triples before executing the strategy.
Its proof of feasibility is used only for legal prefixes. -/
private theorem online {M : Type} (closed : Closed ok) (point : M → S) (charge : M → ℝ)
    (I : List R → M → Prop) (initial : M) (base : I [] initial) (zero : charge initial = 0)
    (allowed : M → R → M → Prop)
    (step : ∀ rs r x, ok (rs ++ [r]) → I rs x → ∃ y, allowed x r y ∧
      hit r (point y) ∧ I (rs ++ [r]) y ∧ charge y = charge x + d (point x) (point y)) :
    ∃ A : Strategy R M, Valid (fun r x => hit r (point x)) ok initial A ∧
      (∀ rs r, ok (rs ++ [r]) → allowed (A rs) r (A (rs ++ [r]))) ∧
      (∀ rs, ok rs → I rs (A rs) ∧ cost d (point ∘ A) rs = charge (A rs)) := by
  classical
  let F (rs : List R) (r : R) (x : M) :=
    if h : ok (rs ++ [r]) ∧ I rs x then (step rs r x h.1 h.2).choose else initial
  let run : List R → M := List.rec (motive := fun _ => M) initial
    (fun r rs x => F rs.reverse r x)
  let A (rs : List R) := run rs.reverse
  have next (rs : List R) (r : R) (valid : ok (rs ++ [r])) (prev : I rs (A rs)) :
      allowed (A rs) r (A (rs ++ [r])) ∧ hit r (point (A (rs ++ [r]))) ∧
      I (rs ++ [r]) (A (rs ++ [r])) ∧
      charge (A (rs ++ [r])) = charge (A rs) + d (point (A rs)) (point (A (rs ++ [r]))) := by
    have eq : A (rs ++ [r]) = F rs r (A rs) := by
      simp only [A,List.reverse_append,List.reverse_singleton,List.singleton_append]
      change F rs.reverse.reverse r (run rs.reverse) = F rs r (run rs.reverse)
      rw [List.reverse_reverse]
    rw [eq]
    unfold F
    rw [dif_pos ⟨valid,prev⟩]
    exact (step rs r _ valid prev).choose_spec
  have inv (rs : List R) (valid : ok rs) :
      I rs (A rs) ∧ cost d (point ∘ A) rs = charge (A rs) := by
    induction rs using List.reverseRecOn with
    | nil => exact ⟨base,zero.symm⟩
    | append_singleton rs r ih =>
      obtain ⟨prev,pay⟩ := ih (closed.2 _ _ valid).1
      obtain ⟨_,_,now,total⟩ := next rs r valid prev
      exact ⟨now, by rw [cost_snoc,pay,total];rfl⟩
  exact ⟨A,⟨rfl,fun rs r v => (next rs r v (inv rs (closed.2 _ _ v).1).1).2.1⟩,
    fun rs r v => (next rs r v (inv rs (closed.2 _ _ v).1).1).1,inv⟩

/-- The block is a suffix measured from the start kept in the phase key.
The key contains the prefix *before* that block, in service-predicate form. -/
structure Memory (R S : Type) where
  key : Key S ℝ
  old : List R
  block : List R
  sunk : ℝ

variable {O : S} {A : S → Strategy R S}

def point (A : S → Strategy R S) (x : Memory R S) := A x.key.start x.block

def charge (d : S → S → ℝ) (A : S → Strategy R S) (x : Memory R S) :=
  x.sunk + cost d (A x.key.start) x.block

def extend (x : Memory R S) (r : R) := { x with block := x.block ++ [r] }

def reset (d : S → S → ℝ) (hit : R → S → Prop) (A : S → Strategy R S) (x : Memory R S)
    (r : R) (y : S) (f : S → ℝ) : Memory R S :=
  let word := (x.old ++ x.block) ++ [r]
  ⟨⟨y,word.map hit,f⟩,word,[],charge d A x + d (point A x) y⟩

/-- Exact transition rule. Equality at the threshold permits the copy to
proceed. Only a strictly larger proposed cost starts a new phase. -/
def Rule (d : S → S → ℝ) (hit : R → S → Prop) (O : S)
    (l gamma : Scale ℝ) (A : S → Strategy R S) (x : Memory R S) (r : R) (next : Memory R S) :=
  ∃ P, Opt d x.key.start ((x.block ++ [r]).map hit) P ∧
    ((cost d (A x.key.start) (x.block ++ [r]) ≤ gamma P ∧ next = extend x r) ∨
    (gamma P < cost d (A x.key.start) (x.block ++ [r]) ∧
      ∃ y f, Work d O (((x.old ++ x.block) ++ [r]).map hit) f ∧
        hit r y ∧ (∀ z, f y + l (d (point A x) y) ≤ f z + l (d (point A x) z)) ∧
        next = reset d hit A x r y f))

structure Safe (d : S → S → ℝ) (hit : R → S → Prop) (O : S)
    (l c gamma : Scale ℝ) (m : Nat) (A : S → Strategy R S) (rs : List R)
    (x : Memory R S) : Prop where
  decomp : rs = x.old ++ x.block
  pref : x.key.pref = x.old.map hit
  based : Based d O x.key
  past : Past d O l c gamma m x.key x.sunk
  current : ∃ p, Opt d x.key.start (x.block.map hit) p ∧ cost d (A x.key.start) x.block ≤ gamma p

private theorem empty (metric : DistLaws d) (gamma : Scale ℝ) (y : S) (B : Strategy R S) :
    ∃ p, Opt d y ([].map hit) p ∧ cost d B [] ≤ gamma p := by
  refine ⟨0,⟨⟨y,Path.idle y⟩,fun z _ h => (metric.nn y z).trans (h.direct metric)⟩,?_⟩
  rw [cost_nil,gamma.zero]

private theorem mono (metric : DistLaws d) {p P : ℝ} {x : S} {u : List R} {r : R}
    (old : Opt d x (u.map hit) p) (full : Opt d x ((u ++ [r]).map hit) P) : p ≤ P := by
  obtain ⟨z,path⟩ := full.1
  obtain ⟨y,q,e,h,k,s⟩ := path.split_aux (u.map hit) ([r].map hit) List.map_append
  rw [← s]
  exact (old.2 y q h).trans (le_add_of_nonneg_right ((metric.nn y z).trans (k.direct metric)))

private theorem nonexp (laws : Laws a b l) (z : ℝ) (hz : 0 ≤ z) : l z ≤ z := by
  have p := laws.parameters z
  have q := a.nn (add_nonneg hz hz)
  have u := l.nn hz
  have t := b.mono (five_large hz)
  rw [laws.beta z,twice] at t
  linarith

def Copy (d : S → S → ℝ) (hit : R → S → Prop) (ok : List R → Prop)
    (c : Scale ℝ) (m : Nat) (A : S → Strategy R S) :=
  ∀ x, Valid hit ok x (A x) ∧
    ∀ rs, ok rs → ∀ P w, Opt d x (rs.map hit) P → FreeWork d (rs.map hit) w →
      ∀ v, Independent d w v m → cost d (A x) rs ≤ c (P + sum (fun i => w (v i)) m)

theorem step (closed : Closed ok) (regular : Regular d hit ok)
    (metric : DistLaws d) (laws : Laws a b l) (copy : Copy d hit ok c m A)
    (rs : List R) (r : R) (x : Memory R S) (valid : ok (rs ++ [r]))
    (safe : Safe d hit O l c gamma m A rs x) :
    ∃ y, Rule d hit O l gamma A x r y ∧ hit r (point A y) ∧
      Safe d hit O l c gamma m A (rs ++ [r]) y ∧
      charge d A y = charge d A x + d (point A x) (point A y) := by
  have all := valid
  rw [safe.decomp] at all
  have sub : ok (x.block ++ [r]) := (closed.2 _ _ (by rw [← List.append_assoc]; exact all :
    ok (x.old ++ (x.block ++ [r])))).2
  obtain ⟨⟨P,hP⟩,⟨w,hw⟩,_⟩ := regular x.key.start _ sub
  by_cases h : cost d (A x.key.start) (x.block ++ [r]) ≤ gamma P
  · refine ⟨extend x r, ⟨P,hP,.inl ⟨h,rfl⟩⟩, (copy _).1.2 _ _ sub, ?_, ?_⟩
    · exact ⟨by rw [safe.decomp,List.append_assoc]; rfl,safe.pref,safe.based,safe.past,P,hP,h⟩
    · simp only [point,charge,extend,cost_snoc,add_assoc]
  · obtain ⟨f,hf,s,n,hs,hv⟩ := (regular O _ all).2.2
    obtain ⟨y,hy,minimal,_⟩ := work_minimizer (serves:=hit r) laws.total metric.tri metric.sym
      metric.nn (nonexp laws) hs (fun i hi => hv i hi _ r rfl) (point A x)
    let next := reset d hit A x r y f
    let u : Frame S ℝ := ⟨(x.block ++ [r]).map hit,P,cost d (A x.key.start) (x.block ++ [r]),
        cost d (A x.key.start) x.block,point A x,w⟩
    have hpos : point A next = y := (copy y).1.1
    have done : History.Closed d O l c gamma m x.key u next.key := by
      obtain ⟨p,hp,accepted⟩ := safe.current
      have reaches := cost_direct metric (A x.key.start) x.block
      rw [(copy _).1.1] at reaches
      refine ⟨safe.based,⟨hP,accepted.trans (gamma.mono (mono metric hp hP))⟩,?_,hw,
        le_of_not_ge h, (copy _).2 _ sub _ _ hP hw, reaches,minimal⟩
      simp only [next,reset,u,safe.pref,List.append_assoc,List.map_append]
    refine ⟨next,⟨P,hP,.inr ⟨lt_of_not_ge h,y,f,hf,hy,minimal,rfl⟩⟩,by rw [hpos];exact hy,?_,?_⟩
    · refine ⟨?_,rfl,⟨hf,s,n,hs⟩,safe.past.push done,empty metric gamma y (A y)⟩
      simp only [next,reset,safe.decomp,List.append_nil]
    · rw [hpos]
      change charge d A x + d (point A x) y + cost d (A y) [] = _
      rw [cost_nil,add_zero]

end Restart

/-- Produce one deterministic online strategy whose internal transitions
satisfy the threshold and jump rules on *all* legal finite prefixes. -/
theorem Restart.strategy (closed : Closed ok) (regular : Regular d hit ok)
    (metric : DistLaws d) (laws : Laws a b l) (gamma : Scale ℝ) {A : S → Strategy R S}
    (copy : Restart.Copy d hit ok c m A) (O : S) :
    ∃ M : Strategy R (Restart.Memory R S),
      Valid hit ok O (Restart.point A ∘ M) ∧
      (∀ rs r, ok (rs ++ [r]) → Restart.Rule d hit O l gamma A (M rs) r (M (rs ++ [r]))) ∧
      (∀ rs, ok rs → Restart.Safe d hit O l c gamma m A rs (M rs) ∧
        cost d (Restart.point A ∘ M) rs = Restart.charge d A (M rs)) := by
  obtain ⟨f,hf,s,j,hs,_⟩ := (regular O [] closed.1).2.2
  let init : Restart.Memory R S := ⟨⟨O,[],f⟩,[],[],0⟩
  have base : Restart.Safe d hit O l c gamma m A [] init :=
    ⟨rfl,rfl,⟨hf,s,j,hs⟩,Past.initial rfl rfl,Restart.empty metric gamma O (A O)⟩
  have zero : Restart.charge d A init = 0 := by
    change 0 + cost d (A O) [] = 0
    rw [cost_nil,zero_add]
  obtain ⟨M,valid,rule,hM⟩ := Restart.online closed (Restart.point A) (Restart.charge d A)
    (Restart.Safe d hit O l c gamma m A) init base zero (Restart.Rule d hit O l gamma A)
    (Restart.step closed regular metric laws copy)
  exact ⟨M,⟨by rw [Function.comp_apply,valid.1]; exact (copy O).1.1, valid.2⟩,rule,hM⟩

/-- Operational strict transformation. The scalar laws and the values U,
J and T are kept separate to allow checking the numerical bound after
substituting the paper's parameters. No trace or copy behavior is assumed
other than the stated start-up bound and ordinary service validity. -/
theorem strict_online (closed : Closed ok) (regular : Regular d hit ok)
    (metric : DistLaws d) (hm : 2 ≤ m)
    (laws : Laws a b l)
    (positive : ∀ v u, c v ≤ c u → v ≤ u)
    (commutes : ∀ v, b (c v) = c (b v))
    (parameter : ∀ v, gamma v + c (l v) = c v + b (gamma v))
    (pos : ∀ x y, l x ≤ l y → x ≤ y)
    (contract : ∀ x y, x + twice (l y) ≤ y + twice (l x) → x ≤ y)
    (copy : ∀ O : S, ∃ A : Strategy R S, Valid hit ok O A ∧
      ∀ rs, ok rs → ∀ P w, Opt d O (rs.map hit) P → FreeWork d (rs.map hit) w →
      ∀ v, Independent d w v m → cost d A rs ≤ c (P + sum (fun i => w (v i)) m)) :
    ∀ O : S, ∃ A : Strategy R S, Valid hit ok O A ∧ ∀ rs, ok rs →
      ∀ D, Opt d O (rs.map hit) D → ∀ U J T,
      a.iter (m-1) (l U) = D → l J = twice U + gamma U → T = twice (c D) + twice (l T) →
      cost d A rs ≤ gamma U + J + T := by
  intro O
  let A := fun x => (copy x).choose
  have copied : Restart.Copy d hit ok c m A := fun x => (copy x).choose_spec
  obtain ⟨M,valid,_,all⟩ := Restart.strategy closed regular metric laws gamma copied O
  refine ⟨_,valid,?_⟩
  intro rs h D whole U J T budget jumpBound target
  obtain ⟨safe,price⟩ := all rs h
  obtain ⟨P,hP,accept⟩ := safe.current
  let live : Frame S ℝ :=
    ⟨(M rs).block.map hit,P,0,cost d (A (M rs).key.start) (M rs).block,Restart.point A (M rs),fun _ => 0⟩
  have paid : Paid d gamma (M rs).key live := ⟨hP,accept⟩
  have wh : Opt d O ((M rs).key.pref ++ live.block) D := by
    have dec := congrArg (List.map hit) safe.decomp
    rw [List.map_append, ← safe.pref] at dec
    rw [dec] at whole
    exact whole
  rw [price]
  exact safe.past.bound safe.based paid laws metric (fun _ _ => le_antisymm) hm
    positive commutes parameter pos contract budget jumpBound target wh

end Online
