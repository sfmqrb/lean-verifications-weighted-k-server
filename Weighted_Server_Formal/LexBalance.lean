import LexEncode
import Pair
import Game

/-!
Theorem 5.2 via the precise strategy described in the text. Play Bal,
refusing the first proposal which puts its cumulative cost strictly above
the phase threshold. Break jump ties by the order of first appearance.
-/
noncomputable section
namespace Online.LexBalance
open Phase LexJump
open scoped Classical NNReal
variable {X Y R : Type} {dx ex : X → X → ℝ} {dy ey : Y → Y → ℝ}
  {rx : R → Option X} {ry : R → Option Y} {ok : List R → Prop}

def metric (dx : X → X → ℝ) (dy : Y → Y → ℝ) : Space (Pair.Slots X Y)
  | false => dx
  | true => dy

def names (rx : R → Option X) (ry : R → Option Y) (r : R) : Names (Pair.Slots X Y)
  | false => (rx r).toList
  | true => (ry r).toList

def slots : (X × Y) ≃ State (Pair.Slots X Y) where
  toFun p := fun b => match b with
    | false => p.1
    | true => p.2
  invFun x := (x false,x true)
  left_inv _ := rfl
  right_inv x := by funext b; cases b <;> rfl

def encoding (dx : X → X → ℝ) (dy : Y → Y → ℝ) (rx : R → Option X) (ry : R → Option Y) :
    Encoding (Pair.dist dx dy) (Pair.hit rx ry) (metric dx dy) (names rx ry) where
  encode := slots
  dist x y := by simp [Pair.dist,productDist,Fintype.sum_bool,metric,slots,add_comm]
  serve r x := by simp [LexJump.serves,productHit,Pair.hit,names,slots]

theorem law (mx : DistLaws dx) (my : DistLaws dy) :
    ∀ i, DistLaws (metric dx dy i)
  | false => mx
  | true => my

theorem named_slots (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r,ry r) ≠ (none,none)) :
    ∀ rs, ok rs → ∀ r ∈ rs, ∃ i y, y ∈ names rx ry r i := by
  intro rs h r hr
  have ne := named rs h r hr
  cases hx : rx r with
  | some x => exact ⟨false,x,by simp [names,hx]⟩
  | none =>
    cases hy : ry r with
    | some y => exact ⟨true,y,by simp [names,hy]⟩
    | none => simp [hx,hy] at ne

def policy (mx : DistLaws dx) (my : DistLaws dy) (rx : R → Option X) (ry : R → Option Y) :=
  (encoding dx dy rx ry).replay 4 (by norm_num) (Pair.play mx my rx ry)

def Seen (rx : R → Option X) (o : X) (rs : List R) (x : X) :=
  x = o ∨ ∃ r ∈ rs, rx r = some x

/-- Keep the actual Bal witness in the conclusion of the start-up estimate.
The three-path estimate is the same one as in Pair.startup. -/
theorem balance_copy (mx : DistLaws dx) (my : DistLaws dy)
    (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r, ry r) ≠ (none,none)) :
    Restart.Copy (Pair.dist dx dy) (Pair.hit rx ry) ok (factor 4 (by norm_num)) 3
      (Pair.play mx my rx ry) := by
  intro O
  refine ⟨⟨rfl,fun u r hu =>
    (Pair.snoc mx my rx ry O u r (named _ hu r (by simp))).1⟩,?_⟩
  intro rs h P w opt free v independent
  obtain ⟨z,path⟩ := opt.1
  have pos := ((Pair.metric mx my).nn _ _).trans (path.direct (Pair.metric mx my))
  obtain ⟨p⟩ := Pair.frames mx my path
  obtain ⟨oa,pa⟩ := (free (v 0)).1
  obtain ⟨ob,pb⟩ := (free (v 1)).1
  obtain ⟨oc,pc⟩ := (free (v 2)).1
  obtain ⟨a⟩ := Pair.frames mx my pa
  obtain ⟨b⟩ := Pair.frames mx my pb
  obtain ⟨c⟩ := Pair.frames mx my pc
  obtain ⟨A,ha⟩ := a.labels
  obtain ⟨B,hb⟩ := b.labels
  obtain ⟨C,hc⟩ := c.labels
  have symm : ∀ (i : Bool) x y, (Pair.slotsD mx my i).d x y = (Pair.slotsD mx my i).d y x := by
    intro i; cases i
    · exact Pair.lift_symm mx
    · exact Pair.lift_symm my
  have zero : ∀ (i : Bool) x, (Pair.slotsD mx my i).d x x = 0 := by
    intro i; cases i
    · exact Pair.lift_zero mx
    · exact Pair.lift_zero my
  have bound := Bypass.oneSidedStartup (P:=Pair.Slots X Y) le_total (Pair.slotsD mx my) symm zero
    (List.range rs.length) (Pair.names rx ry rs) O.1 O.2 (fun i => (p.p i).1) (fun i => (p.p i).2)
    ⟨P,pos⟩ (NNReal.coe_le_coe.mp (p.offline mx my)) p.covers
    (Pair.coords a.p) (Pair.coords b.p) (Pair.coords c.p) A B C ha hb hc
    (a.separated b mx my (independent 0 1 (by decide) (by decide) (by decide)))
    (a.separated c mx my (independent 0 2 (by decide) (by decide) (by decide)))
    (b.separated c mx my (independent 1 2 (by decide) (by decide) (by decide)))
  have realBound := NNReal.coe_le_coe.mpr bound
  rw [Pair.names_map] at realBound
  simp only [NNReal.coe_add,NNReal.coe_mk,Pair.slotsD,Pair.coords] at realBound
  rw [Pair.price mx my rx ry O rs (named _ h)]
  simp only [Phase.sum, zero_add, Pair.run, factor, mulScale]
  linarith only [realBound,a.legs mx my,b.legs mx my,c.legs mx my,pos]

theorem competitive (mx : DistLaws dx) (my : DistLaws dy)
    (sx : ∀ x y, dx x y = 0 → x = y) (sy : ∀ x y, dy x y = 0 → x = y)
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r,ry r) ≠ (none,none))
    (O : X × Y) :
    Valid (Pair.hit rx ry) ok O (policy mx my rx ry O) ∧
    ∀ rs, ok rs → ∀ t, Opt (Pair.dist dx dy) O (rs.map (Pair.hit rx ry)) t →
      cost (Pair.dist dx dy) (policy mx my rx ry O) rs ≤ 44800 * t := by
  have sep (x y : X × Y) (h : Pair.dist dx dy x y = 0) : x = y := by
    unfold Pair.dist at h
    exact Prod.ext (sx _ _ (by linarith [mx.nn x.1 y.1,my.nn x.2 y.2]))
      (sy _ _ (by linarith [mx.nn x.1 y.1,my.nn x.2 y.2]))
  rw [←show RSS 4 3 = 44800 by norm_num [RSS]]
  exact (encoding dx dy rx ry).competitive (law mx my) sep closed (named_slots named)
    (by norm_num) (balance_copy mx my named) O


private theorem state_step (mx : DistLaws dx) (my : DistLaws dy)
    (nx : DistLaws ex) (ny : DistLaws ey)
    (s : Bypass.State X Y ℝ≥0) (x : Option X) (y : Option Y)
    {P : X → Prop} {Q : Y → Prop} (px : P s.x) (qy : Q s.y)
    (namedX : ∀ a, x = some a → P a) (namedY : ∀ b, y = some b → Q b)
    (hx : ∀ a b, P a → P b → dx a b = ex a b)
    (hy : ∀ a b, Q a → Q b → dy a b = ey a b) :
    let t := Bypass.step (Pair.liftD mx) (Pair.liftD my) s (x,y)
    P t.x ∧ Q t.y ∧ t = Bypass.step (Pair.liftD nx) (Pair.liftD ny) s (x,y) := by
  have Xsame (a) (h : x = some a) :
      (Pair.liftD mx).d s.x a = (Pair.liftD nx).d s.x a :=
    NNReal.eq (hx _ _ px (namedX a h))
  have Ysame (b) (h : y = some b) :
      (Pair.liftD my).d s.y b = (Pair.liftD ny).d s.y b :=
    NNReal.eq (hy _ _ qy (namedY b h))
  dsimp only [Bypass.step]
  split
  · exact ⟨px,qy,rfl⟩
  cases x <;> cases y
  · exact ⟨px,qy,rfl⟩
  · dsimp only; rw [Ysame _ rfl]; exact ⟨px,namedY _ rfl,rfl⟩
  · dsimp only; rw [Xsame _ rfl]; exact ⟨namedX _ rfl,qy,rfl⟩
  · dsimp only
    rw [Xsame _ rfl,Ysame _ rfl]
    split
    · exact ⟨namedX _ rfl,qy,rfl⟩
    · exact ⟨px,namedY _ rfl,rfl⟩

theorem Seen.snoc {x y : X} {rs : List R} (h : Seen rx x rs y) (r : R) :
    Seen rx x (rs ++ [r]) y :=
  h.imp_right fun ⟨a,ha,eq⟩ => ⟨a,List.mem_append_left _ ha,eq⟩

private theorem visible (mx : DistLaws dx) (my : DistLaws dy)
    (nx : DistLaws ex) (ny : DistLaws ey) (O : X × Y) (rs : List R)
    (hx : ∀ a b, Seen rx O.1 rs a → Seen rx O.1 rs b → dx a b = ex a b)
    (hy : ∀ a b, Seen ry O.2 rs a → Seen ry O.2 rs b → dy a b = ey a b) :
    let s := Pair.run mx my rx ry O rs
    Seen rx O.1 rs s.x ∧ Seen ry O.2 rs s.y ∧ s = Pair.run nx ny rx ry O rs := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨Or.inl rfl,Or.inl rfl,rfl⟩
  | append_singleton rs r ih =>
    obtain ⟨px,qy,eq⟩ := ih (fun a b ha hb => hx a b (ha.snoc r) (hb.snoc r))
      (fun a b ha hb => hy a b (ha.snoc r) (hb.snoc r))
    have h := state_step mx my nx ny (Pair.run mx my rx ry O rs) (rx r) (ry r)
      (px.snoc r) (qy.snoc r) (fun a ha => Or.inr ⟨r,by simp,ha⟩)
      (fun b hb => Or.inr ⟨r,by simp,hb⟩) hx hy
    simp only [Pair.run,Bypass.balance,List.map_append,List.map_cons,List.map_nil,
      List.foldl_append,List.foldl_cons,List.foldl_nil] at eq h ⊢
    rw [←eq]
    exact h

private theorem seen_iff {o : X} {rs : List R} {x : X} :
    x ∈ o :: rs.flatMap (fun r => (rx r).toList) ↔ Seen rx o rs x := by
  simp [Seen,List.mem_flatMap]

theorem local_balance (mx : DistLaws dx) (my : DistLaws dy)
    (nx : DistLaws ex) (ny : DistLaws ey) :
    Local (names rx ry) ok (metric dx dy) (metric ex ey)
      ((encoding dx dy rx ry).lift (Pair.play mx my rx ry))
      ((encoding ex ey rx ry).lift (Pair.play nx ny rx ry)) := by
  intro O rs _ same
  obtain ⟨a,b,eq⟩ := visible mx my nx ny (slots.symm O) rs
    (rx:=rx) (ry:=ry)
    (fun x y hx hy => same false x (seen_iff.mpr hx) y (seen_iff.mpr hy))
    (fun x y hx hy => same true x (seen_iff.mpr hx) y (seen_iff.mpr hy))
  constructor
  · intro i
    cases i
    · exact seen_iff.mpr a
    · exact seen_iff.mpr b
  · simp only [Encoding.lift,Function.comp_apply,encoding,Pair.play,eq]

theorem invariant (mx : DistLaws dx) (my : DistLaws dy)
    (nx : DistLaws ex) (ny : DistLaws ey)
    (closed : Closed ok) (named : ∀ rs, ok rs → ∀ r ∈ rs, (rx r,ry r) ≠ (none,none))
    (O : X × Y) (rs : List R) (valid : ok rs)
    (hx : ∀ a b, Seen rx O.1 rs a → Seen rx O.1 rs b → dx a b = ex a b)
    (hy : ∀ a b, Seen ry O.2 rs a → Seen ry O.2 rs b → dy a b = ey a b) :
    Seen rx O.1 rs (policy mx my rx ry O rs).1 ∧ Seen ry O.2 rs (policy mx my rx ry O rs).2 ∧
    policy mx my rx ry O rs = policy nx ny rx ry O rs := by
  have same : Agree (known (names rx ry) (slots O) rs) (metric dx dy) (metric ex ey) := by
    intro i a ha b hb
    cases i
    · exact hx a b (seen_iff.mp ha) (seen_iff.mp hb)
    · exact hy a b (seen_iff.mp ha) (seen_iff.mp hb)
  obtain ⟨seen,eq⟩ := remark_2_3 (law mx my) (law nx ny) closed (named_slots named)
    (local_balance mx my nx ny) lam (gamma 4 (by norm_num)) (slots O) rs valid same
  exact ⟨seen_iff.mp (seen false),seen_iff.mp (seen true),congrArg slots.symm eq⟩


def Named (rx : R → Option X) (ry : R → Option Y) (rs : List R) :=
  ∀ r ∈ rs, (rx r,ry r) ≠ (none,none)

theorem closed_named : Closed (Named rx ry) := by
  refine ⟨by simp [Named],fun u v h =>
    ⟨fun a ha => h _ (List.mem_append_left _ ha),fun b hb => h _ (List.mem_append_right _ hb)⟩⟩

/-- Theorem 5.2 for the concrete transformed Bal strategy. The benchmark
is every chronological list of serving configurations. The strategy uses
only previously named points and is independent of unrevealed distances. -/
theorem theorem_5_2 (mx : DistLaws dx) (my : DistLaws dy)
    (sx : ∀ x y, dx x y = 0 → x = y) (sy : ∀ x y, dy x y = 0 → x = y)
    (O : X × Y) (rx : R → Option X) (ry : R → Option Y) :
    let A := policy mx my rx ry O
    Valid (Pair.hit rx ry) (Named rx ry) O A ∧
    (∀ rs, Named rx ry rs → Seen rx O.1 rs (A rs).1 ∧ Seen ry O.2 rs (A rs).2) ∧
    (∀ rs cs, List.Forall₂ (Pair.hit rx ry) rs cs →
      cost (Pair.dist dx dy) A rs ≤ 44800 * walk (Pair.dist dx dy) O cs) ∧
    ∀ {ex : X → X → ℝ} {ey : Y → Y → ℝ}
      (nx : DistLaws ex) (ny : DistLaws ey) rs, Named rx ry rs →
      (∀ a b, Seen rx O.1 rs a → Seen rx O.1 rs b → dx a b = ex a b) →
      (∀ a b, Seen ry O.2 rs a → Seen ry O.2 rs b → dy a b = ey a b) →
      A rs = policy nx ny rx ry O rs := by
  have named : ∀ rs, Named rx ry rs → ∀ r ∈ rs, (rx r,ry r) ≠ (none,none) := fun _ h => h
  obtain ⟨valid,pay⟩ := competitive mx my sx sy closed_named named O
  refine ⟨valid,?_,?_,?_⟩
  · intro rs h
    obtain ⟨a,b,_⟩ := invariant mx my mx my closed_named named O rs h
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    exact ⟨a,b⟩
  · intro rs cs servesAll
    have h : Named rx ry rs := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
      obtain ⟨len,hs⟩ := List.forall₂_iff_get.mp servesAll
      have hh := hs i hi (by omega)
      simp only [List.get_eq_getElem] at hh
      rcases hh with left | right
      · simp [left]
      · simp [right]
    obtain ⟨t,opt⟩ := (Pair.regular mx my named O rs h).1
    exact (pay rs h t opt).trans (mul_le_mul_of_nonneg_left
      (((opt_iff_route (Pair.metric mx my)).mp opt).2 cs servesAll) (by norm_num))
  · exact fun nx ny rs h hx hy => (invariant mx my nx ny closed_named named O rs h hx hy).2.2

end Online.LexBalance
