import AnchorStream

/-!
Simulation in the online direction. At a prefix we bound the cost of
returning the light to its anchor, and separately the cost of visiting
the latest A-request and then returning. The second bound charges for
moving the current bit to the leaf. Thus whenever the bit visits the
leaf, we can move the light to the new request and retain both bounds.
-/
noncomputable section
namespace PairBridge.Anchor
open ServerCover Online
open scoped Classical
variable {X : Type}

def combine (l a b : X) : PairBridge.State X
  | .L => l
  | .H2 => a
  | .H3 => b

namespace Env
variable (E : Env X)
variable (G : Strategy (Raw X) (Aux X))

def onlineCap (c : Context X) := c.direct + 2*c.span + 2 * cost E.auxD G c.stream

structure Out (c : Context X) (x : PairBridge.State X) (p : ℝ) : Prop where
  slot2 : x .H2 = (G c.stream).1.1
  slot3 : x .H3 = (G c.stream).1.2
  reset : c.fee = 0 → (G c.stream).2 = none
  base : p + E.d (x .L) c.home ≤ E.onlineCap G c
  ready : c.fee ≠ 0 → p + E.d (x .L) c.last + E.d c.last c.home ≤
    E.onlineCap G c + 2*Online.Star.metric (G c.stream).2 (mark c.gap c.fee)

variable {c : Context X} {x : PairBridge.State X} {p : ℝ}

theorem out_ready (h : E.Out G c x p) (g : E.Good c) (r : X) :
    p + E.d (x .L) r + E.d r c.home ≤
    E.onlineCap G c + 2*E.delta c r + 2*Online.Star.metric (G c.stream).2 (mark c.gap (E.price c r)) := by
  by_cases prev : c.fee = 0
  · have res := E.extra_nn g
    have pos := add_nonneg (E.nn c.home r) res
    rw [delta,if_pos prev,price,if_pos prev,h.reset prev,radius_mark _ pos]
    linarith only [h.base, E.D.tri (x .L) c.home r,E.D.sym c.home r,res]
  · rw [delta,if_neg prev,price,if_neg prev]
    linarith only [h.ready prev,E.D.tri (x .L) c.last r,E.D.tri r c.last c.home,E.D.sym c.last r]

def toll (s t : Aux X) : ℝ := E.dx s.1.1 t.1.1 + E.dy s.1.2 t.1.2

theorem toll_nn (s t : Aux X) : 0 ≤ E.toll s t := add_nonneg (E.x_laws.nn _ _) (E.y_laws.nn _ _)

theorem advance_cost (h : E.Out G c x p) (l : X) (s : Aux X) :
    E.dist x (combine l s.1.1 s.1.2) = E.d (x .L) l + E.toll (G c.stream) s := by
  simp only [dist,three,one_mul,combine,h.slot2,h.slot3,toll,dx,dy,d,add_assoc]

theorem newCap (r : X) : E.onlineCap G (E.serveA c r) =
    E.onlineCap G c + 2 * E.delta c r +
    2 * E.toll (G c.stream) (G (E.serveA c r).stream) +
    2 * Online.Star.metric (G c.stream).2 (G (E.serveA c r).stream).2 := by
  simp only [onlineCap,serveA,cost_snoc,auxD,By.dist,toll]
  ring

theorem anchorCap (r : X) : E.onlineCap G (E.anchor c r) =
    E.onlineCap G c + E.d c.home r +
    2 * E.toll (G c.stream) (G (E.anchor c r).stream) +
    2 * Online.Star.metric (G c.stream).2 (G (E.anchor c r).stream).2 := by
  simp only [onlineCap,anchor,cost_snoc,auxD,By.dist,toll]
  ring

theorem hold_slots {r : X} (s : Aux X) (l : X) (a : E.A r) (hy : hit (E.query c r) s)
    (nb : s.2 ≠ mark c.gap (E.price c r)) : hit3S E.elig r (combine l s.1.1 s.1.2) := by
  rcases hy with (h|h)|h
  · rw [query_left] at h
    split at h
    · exact ⟨.H2,(Option.some.inj h).symm,by assumption⟩
    · contradiction
  · rw [query_right _ _ a] at h
    split at h
    · exact ⟨.H3,(Option.some.inj h).symm,by assumption⟩
    · contradiction
  · exact False.elim (nb h.symm)

/-- The slots are copied on every request, including resets. At an anchor
the bit is at the centre and the light must move to the anchor. At an
A-request it moves exactly when the bit is at the current gap's leaf. -/
def move (x : PairBridge.State X) (r : X) (c : Context X) : PairBridge.State X :=
  let s := G c.stream
  combine (if s.2 = mark c.gap c.fee then r else x .L) s.1.1 s.1.2

def playRev : List X → PairBridge.State X
  | [] => E.O
  | r :: rs => move G (playRev rs) r (E.run (rs.reverse ++ [r]))

def policy : Strategy X (PairBridge.State X) := fun rs => E.playRev G rs.reverse

theorem policy_snoc (rs : List X) (r : X) :
    E.policy G (rs ++ [r]) = move G (E.policy G rs) r (E.run (rs ++ [r])) := by
  simp only [policy,List.reverse_append,List.reverse_singleton,List.singleton_append,
    playRev,List.reverse_reverse]

theorem simA_move (h : E.Out G c x p) (g : E.Good c) (r : X) (a : E.A r)
    (hitG : hit (E.query c r) (G (E.serveA c r).stream)) :
    let y := move G x r (E.serveA c r)
    hit3S E.elig r y ∧ E.Out G (E.serveA c r) y (p + E.dist x y) := by
  let s := G (E.serveA c r).stream
  have hp := E.newPositive g a
  have costEq := E.newCap G (c:=c) r
  have edge := E.toll_nn (G c.stream) s
  have bit := Online.Star.metric_laws.nn (G c.stream).2 s.2
  have far := E.out_ready G h g r
  have tri := Online.Star.metric_laws.tri (G c.stream).2 s.2 (mark c.gap (E.price c r))
  have deltaNN := E.delta_nn c r
  change let y := combine (if s.2 = mark c.gap (E.price c r) then r else x .L) s.1.1 s.1.2
         hit3S E.elig r y ∧ E.Out G (E.serveA c r) y (p + E.dist x y)
  by_cases used : s.2 = mark c.gap (E.price c r)
  · rw [if_pos used]
    refine ⟨⟨.L,rfl,E.light r⟩,rfl,rfl,fun hz =>
      False.elim ((ne_of_gt hp) hz),?_,?_⟩
    · rw [advance_cost E G h r s,costEq]
      change p + (E.d (x .L) r + E.toll (G c.stream) s) + E.d r c.home ≤
        E.onlineCap G c + 2 * E.delta c r + 2 * E.toll (G c.stream) s + 2 * Online.Star.metric (G c.stream).2 s.2
      rw [used]
      linarith only [far,edge]
    · intro _
      rw [advance_cost E G h r s,costEq]
      change p + (E.d (x .L) r + E.toll (G c.stream) s) + E.d r r + E.d r c.home ≤
        E.onlineCap G c + 2 * E.delta c r + 2 * E.toll (G c.stream) s + 2 * Online.Star.metric (G c.stream).2 s.2 +
        2 * Online.Star.metric s.2 (mark c.gap (E.price c r))
      rw [E.metric.zero,used,Online.Star.metric_laws.zero]
      linarith only [far,edge]
  · rw [if_neg used]
    refine ⟨E.hold_slots s _ a hitG used,rfl,rfl,fun hz =>
      False.elim ((ne_of_gt hp) hz),?_,?_⟩
    · rw [advance_cost E G h (x .L) s,costEq]
      change p + (E.d (x .L) (x .L) + E.toll (G c.stream) s) + E.d (x .L) c.home ≤
        E.onlineCap G c + 2 * E.delta c r + 2 * E.toll (G c.stream) s + 2 * Online.Star.metric (G c.stream).2 s.2
      rw [E.metric.zero]
      linarith only [h.base,deltaNN,edge,bit]
    · intro _
      rw [advance_cost E G h (x .L) s,costEq]
      change p + (E.d (x .L) (x .L) + E.toll (G c.stream) s) + E.d (x .L) r + E.d r c.home ≤
        E.onlineCap G c + 2 * E.delta c r + 2 * E.toll (G c.stream) s + 2 * Online.Star.metric (G c.stream).2 s.2 +
        2 * Online.Star.metric s.2 (mark c.gap (E.price c r))
      rw [E.metric.zero]
      linarith only [far,edge,tri]

theorem simA (h : E.Out G c x p) (g : E.Good c) (r : X) (a : E.A r)
    (hitG : hit (E.query c r) (G (E.serveA c r).stream)) :
    ∃ y, hit3S E.elig r y ∧ E.Out G (E.serveA c r) y (p + E.dist x y) :=
  ⟨_,E.simA_move G h g r a hitG⟩

theorem simB_move (h : E.Out G c x p) (r : X) (hitG : hit (reset (c.gap + 1)) (G (E.anchor c r).stream)) :
    let y := move G x r (E.anchor c r)
    hit3S E.elig r y ∧ E.Out G (E.anchor c r) y (p + E.dist x y) := by
  let s := G (E.anchor c r).stream
  have zero : s.2 = none := by
    rcases hitG with (a|a)|a
    · cases a
    · cases a
    · exact a.symm
  change let y := combine (if s.2 = mark (c.gap+1) 0 then r else x .L) s.1.1 s.1.2
         hit3S E.elig r y ∧ E.Out G (E.anchor c r) y (p + E.dist x y)
  rw [mark_zero,if_pos zero]
  refine ⟨⟨.L,rfl,E.light r⟩,rfl,rfl,fun _ => zero,?_,
    fun hne => False.elim (hne rfl)⟩
  rw [advance_cost E G h r s,anchorCap E G]
  change p + (E.d (x .L) r + E.toll (G c.stream) s) + E.d r r ≤
    E.onlineCap G c + E.d c.home r + 2 * E.toll (G c.stream) s + 2 * Online.Star.metric (G c.stream).2 s.2
  rw [E.metric.zero]
  linarith only [h.base,E.D.tri (x .L) c.home r,E.toll_nn (G c.stream) s,
    Online.Star.metric_laws.nn (G c.stream).2 s.2]

theorem simB (h : E.Out G c x p) (r : X)
    (hitG : hit (reset (c.gap + 1)) (G (E.anchor c r).stream)) :
    ∃ y, hit3S E.elig r y ∧ E.Out G (E.anchor c r) y (p + E.dist x y) :=
  ⟨_,E.simB_move G h r hitG⟩

theorem simulatePolicy (hg : Valid hit legal E.start G) :
    Valid (hit3S E.elig) (fun _ => True) E.O (E.policy G) ∧
      ∀ rs, E.Out G (E.run rs) (E.policy G rs) (cost E.dist (E.policy G) rs) := by
  let J (rs : List X) := E.Out G (E.run rs) (E.policy G rs) (cost E.dist (E.policy G) rs)
  have initOK : J [] := by
    change E.Out G E.init E.O 0
    refine ⟨?_,?_,?_,?_,fun h => False.elim (h rfl)⟩
    · simp [init,hg.1,start]
    · simp [init,hg.1,start]
    · simp [init,hg.1,start]
    · simp [onlineCap,init, E.metric.zero]
  have step (rs : List X) (r : X) (h : J rs) :
      hit3S E.elig r (E.policy G (rs ++ [r])) ∧ J (rs ++ [r]) := by
    have g := (E.good (rs ++ [r])).1
    unfold J
    rw [cost_snoc,E.policy_snoc]
    rw [E.run_snoc] at g ⊢
    by_cases a : E.A r
    · rw [E.stepA _ a] at g ⊢
      exact E.simA_move G h (E.good rs) r a (hg.2 _ _ g)
    · rw [E.stepB _ a] at g ⊢
      exact E.simB_move G h r (hg.2 _ _ g)
  have all (rs : List X) : J rs := by
    induction rs using List.reverseRecOn with
    | nil => exact initOK
    | append_singleton rs r ih => exact (step rs r ih).2
  exact ⟨⟨rfl,fun rs r _ => (step rs r (all rs)).1⟩,all⟩

theorem simulate (hg : Valid hit legal E.start G) :
    ∃ A', Valid (hit3S E.elig) (fun _ => True) E.O A' ∧
      ∀ rs, cost E.dist A' rs ≤ E.onlineCap G (E.run rs) := by
  obtain ⟨v,inv⟩ := E.simulatePolicy G hg
  refine ⟨E.policy G,v,?_⟩
  intro rs
  exact (le_add_of_nonneg_right (E.nn _ _)).trans (inv rs).base

end Env
end PairBridge.Anchor
