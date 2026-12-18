import BypassOnline
import LexBalance

/-!
The exact algorithm of §5.4. Two transformed Bal policies take one slot
and the bit. The third takes both slots and filters out resets. The dyadic
combiner is itself transformed. Both levels use first-appearance order.
-/
noncomputable section
namespace Online.By.Lex
open LexJump
open scoped Classical

local instance : LinearOrder (Option Bool) := inferInstanceAs (LinearOrder (WithBot Bool))

abbrev Axes (X Y Z : Type) : Option Bool → Type
  | none => X
  | some false => Y
  | some true => Z

variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
  {rx : R → Option X} {ry : R → Option Y} {rb : R → Z} {z : Z}

def space (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ) : Space (Axes X Y Z)
  | none => dx
  | some false => dy
  | some true => db

def request (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (r : R) : Names (Axes X Y Z)
  | none => (rx r).toList
  | some false => (ry r).toList
  | some true => [rb r]

def pack : By.State X Y Z ≃ LexJump.State (Axes X Y Z) where
  toFun p := fun i => match i with
    | none => p.1.1
    | some false => p.1.2
    | some true => p.2
  invFun q := ((q none,q (some false)),q (some true))
  left_inv _ := rfl
  right_inv _ := by funext i; rcases i with _|(_|_) <;> rfl

def encoding (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) :
    Encoding (By.dist dx dy db) (By.hit rx ry rb) (space dx dy db) (request rx ry rb) where
  encode := pack
  dist a b := by
    simp [productDist,Fintype.sum_option,Fintype.sum_bool,By.dist,space,pack,add_assoc,add_comm,
      add_left_comm]
  serve r a := by
    simp [serves,productHit,Option.exists,request,pack,By.hit,or_assoc,or_comm,or_left_comm,eq_comm]
    tauto

theorem law (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db) :
    ∀ i, Phase.DistLaws (space dx dy db i)
  | none => mx
  | some false => my
  | some true => mb

theorem available : ∀ rs, Legal rx ry rb z rs → ∀ r ∈ rs, ∃ i y, y ∈ request rx ry rb r i :=
  fun _ _ r _ => ⟨some true,rb r,List.mem_singleton_self _⟩

def pair (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (O : X × Y) : Oracle X Y :=
  LexBalance.policy mx my Prod.fst Prod.snd O

def initial (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) (O : By.State X Y Z) :=
  combined dx dy db rx ry rb z O (pair mx mb (O.1.1,O.2)) (pair my mb (O.1.2,O.2))
    (pair mx my O.1)

def policy (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) :=
  (encoding dx dy db rx ry rb).replay (48*44800) (by norm_num) (initial mx my mb rx ry rb z)

theorem competitive (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (sx : ∀ x y, dx x y = 0 → x = y) (sy : ∀ x y, dy x y = 0 → x = y)
    (sb : ∀ x y, db x y = 0 → x = y)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) (O : By.State X Y Z) :
    let A := policy mx my mb rx ry rb z O
    Valid (By.hit rx ry rb) (Legal rx ry rb z) O A ∧
    ∀ rs, Legal rx ry rb z rs → ∀ t, Phase.Opt (By.dist dx dy db) O (rs.map (By.hit rx ry rb)) t →
      cost (By.dist dx dy db) A rs ≤ 17203212800 * t := by
  have sep (a b : By.State X Y Z) (h : By.dist dx dy db a b = 0) : a = b := by
    unfold By.dist at h
    have i := mx.nn a.1.1 b.1.1
    have j := my.nn a.1.2 b.1.2
    have k := mb.nn a.2 b.2
    exact Prod.ext (Prod.ext (sx _ _ (by linarith)) (sy _ _ (by linarith))) (sb _ _ (by linarith))
  rw [←show RSS (48*44800) 3 = 17203212800 by norm_num [RSS]]
  apply (encoding dx dy db rx ry rb).competitive (law mx my mb) sep closed available (by norm_num)
    (A:=initial mx my mb rx ry rb z)
  intro o
  exact copy_bound (O:=o) mx my mb rx ry rb z
    (LexBalance.competitive mx mb sx sb named_closed (fun _ h => h) _)
    (LexBalance.competitive my mb sy sb named_closed (fun _ h => h) _)
    (LexBalance.competitive mx my sx sy named_closed (fun _ h => h) _)

open LexBalance (Seen)
variable {ex : X → X → ℝ} {ey : Y → Y → ℝ} {eb : Z → Z → ℝ}
  {O : By.State X Y Z} {rs : List R}

def Same (dx ex : X → X → ℝ) (rx : R → Option X) (x : X) (rs : List R) :=
  ∀ a b, Seen rx x rs a → Seen rx x rs b → dx a b = ex a b

theorem extend {x a : X} {ts : List R} (h : rs ⊆ ts) (s : Seen rx x rs a) : Seen rx x ts a := by
  rcases s with e|⟨r,hr,e⟩
  · exact Or.inl e
  · exact Or.inr ⟨r,h hr,e⟩

theorem Same.restrict {x : X} {ts : List R} (s : Same dx ex rx x rs) (h : ts ⊆ rs) :
    Same dx ex rx x ts := fun _ _ a b => s _ _ (extend h a) (extend h b)

theorem projection (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey)
    {o : X × Y} (valid : named rx ry rs)
    (hx : Same dx ex rx o.1 rs) (hy : Same dy ey ry o.2 rs) :
    let q := project rx ry (pair mx my o) rs
    Seen rx o.1 rs q.1 ∧ Seen ry o.2 rs q.2 ∧ q = project rx ry (pair nx ny o) rs := by
  let words := rs.map (fun r => (rx r,ry r))
  have live : named Prod.fst Prod.snd words := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact valid r hr
  have first {a} : Seen Prod.fst o.1 words a → Seen rx o.1 rs a := by
    rintro (e|⟨p,hp,e⟩)
    · exact Or.inl e
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact Or.inr ⟨r,hr,e⟩
  have second {a} : Seen Prod.snd o.2 words a → Seen ry o.2 rs a := by
    rintro (e|⟨p,hp,e⟩)
    · exact Or.inl e
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact Or.inr ⟨r,hr,e⟩
  obtain ⟨a,b,c⟩ := LexBalance.invariant mx my nx ny
    (rx:=Prod.fst) (ry:=Prod.snd) named_closed (fun _ h => h) o words live
    (fun _ _ ha hb => hx _ _ (first ha) (first hb))
    (fun _ _ ha hb => hy _ _ (second ha) (second hb))
  exact ⟨first a, second b,c⟩

def pool (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) (O : By.State X Y Z) :=
  candidates rx ry rb z O (pair mx mb (O.1.1,O.2)) (pair my mb (O.1.2,O.2)) (pair mx my O.1)

def Known (rx : R → Option X) (ry : R → Option Y) (rb : R → Z)
    (O : By.State X Y Z) (rs : List R) (q : By.State X Y Z) :=
  Seen rx O.1.1 rs q.1.1 ∧ Seen ry O.1.2 rs q.1.2 ∧ Seen (fun r => some (rb r)) O.2 rs q.2

theorem choices (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey) (nb : Phase.DistLaws eb)
    (live : Legal rx ry rb z rs) (hx : Same dx ex rx O.1.1 rs) (hy : Same dy ey ry O.1.2 rs)
    (hb : Same db eb (fun r => some (rb r)) O.2 rs) (i : Fin 3) :
    let q := pool mx my mb rx ry rb z O i rs
    Known rx ry rb O rs q ∧ q = pool nx ny nb rx ry rb z O i rs := by
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl
  · obtain ⟨a,b,c⟩ := projection mx mb nx nb (o:=(O.1.1,O.2)) (bit_named _ _ _) hx hb
    exact ⟨⟨a,Or.inl rfl,b⟩,congrArg (fun u => ((u.1,O.1.2),u.2)) c⟩
  · obtain ⟨a,b,c⟩ := projection my mb ny nb (o:=(O.1.2,O.2)) (bit_named _ _ _) hy hb
    exact ⟨⟨Or.inl rfl,a,b⟩,congrArg (fun u => ((O.1.1,u.1),u.2)) c⟩
  · let ts := rs.filter (fun r => decide (rb r ≠ z))
    have sub : ts ⊆ rs := fun _ ha => (List.mem_filter.mp ha).1
    have avail : named rx ry ts := by
      intro r hr eq
      obtain ⟨h,h'⟩ := List.mem_filter.mp hr
      exact (of_decide_eq_true h') ((live.1 r h).mp (Prod.mk.inj eq))
    obtain ⟨a,b,c⟩ := projection mx my nx ny (o:=O.1) avail (hx.restrict sub) (hy.restrict sub)
    refine ⟨⟨extend sub a,extend sub b,?_⟩,Prod.ext c rfl⟩
    change Seen _ _ _ (if ∀ r ∈ rs, rb r ≠ z then O.2 else z)
    split
    · exact Or.inl rfl
    next h =>
      push_neg at h
      obtain ⟨r,hr,e⟩ := h
      exact Or.inr ⟨r,hr,congrArg some e⟩

private theorem equal_cost {S : Type} {D E : S → S → ℝ} {A B : Strategy R S}
    {ok : List R → Prop} (cls : Closed ok) (live : ok rs)
    (same : ∀ t r, t ++ [r] ⊆ rs → ok (t ++ [r]) →
      D (A t) (A (t ++ [r])) = E (B t) (B (t ++ [r]))) :
    cost D A rs = cost E B rs := by
  suffices ∀ t, t ⊆ rs → ok t → cost D A t = cost E B t from this rs (fun _ h => h) live
  intro t
  induction t using List.reverseRecOn with
  | nil => exact fun _ _ => rfl
  | append_singleton t r ih =>
    intro sub h
    rw [cost_snoc,cost_snoc,ih (fun _ a => sub (List.mem_append_left _ a)) (cls.2 _ _ h).1,
      same t r sub h]

private theorem same_step {a b u v : By.State X Y Z} (hx : Same dx ex rx O.1.1 rs)
    (hy : Same dy ey ry O.1.2 rs) (hb : Same db eb (fun r => some (rb r)) O.2 rs)
    {t s : List R} (sl : t ⊆ rs) (sr : s ⊆ rs)
    (old : Known rx ry rb O t a ∧ a = u) (now : Known rx ry rb O s b ∧ b = v) :
    By.dist dx dy db a b = By.dist ex ey eb u v := by
  rw [←old.2,←now.2]
  unfold By.dist
  rw [hx _ _ (extend sl old.1.1) (extend sr now.1.1),
    hy _ _ (extend sl old.1.2.1) (extend sr now.1.2.1),
    hb _ _ (extend sl old.1.2.2) (extend sr now.1.2.2)]

theorem expenses (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey) (nb : Phase.DistLaws eb)
    (live : Legal rx ry rb z rs) (hx : Same dx ex rx O.1.1 rs) (hy : Same dy ey ry O.1.2 rs)
    (hb : Same db eb (fun r => some (rb r)) O.2 rs) (i : Fin 3) :
    cost (By.dist dx dy db) (pool mx my mb rx ry rb z O i) rs =
    cost (By.dist ex ey eb) (pool nx ny nb rx ry rb z O i) rs := by
  apply equal_cost closed live
  intro t r sub h
  have prior := (closed.2 _ _ h).1
  have sub' : t ⊆ rs := fun _ ha => sub (List.mem_append_left _ ha)
  exact same_step (O:=O) hx hy hb sub' sub
    (choices mx my mb nx ny nb (O:=O) prior (hx.restrict sub') (hy.restrict sub') (hb.restrict sub') i)
    (choices mx my mb nx ny nb (O:=O) h (hx.restrict sub) (hy.restrict sub) (hb.restrict sub) i)

private theorem picks {S : Type} {D E : S → S → ℝ} {A B : Fin 3 → Strategy R S}
    (ok : List R → Prop) (hs : ∀ t, t ⊆ rs → ok t →
      ∀ i, cost D (A i) t = cost E (B i) t)
    (closed' : Closed ok) (live : ok rs) :
    Combine.pick D A (fun _ => ok) (by decide) rs =
    Combine.pick E B (fun _ => ok) (by decide) rs := by
  let l := fun _ : Fin 3 => ok
  have eq (t) (sub : t ⊆ rs) (h : ok t) : Combine.level D A l t = Combine.level E B l t := by
    apply congrArg Combine.dyadic
    obtain ⟨i,_,hi⟩ := (Combine.best_spec D A l t (i:=0) h).1
    obtain ⟨j,_,hj⟩ := (Combine.best_spec E B l t (i:=0) h).1
    exact le_antisymm
      (((Combine.best_spec D A l t (i:=j) h).2.trans_eq (hs t sub h j)).trans_eq hj)
      (((Combine.best_spec E B l t (i:=i) h).2.trans_eq (hs t sub h i).symm).trans_eq hi)
  have held (t) (sub : t ⊆ rs) (h : ok t) : Combine.pool D A l t = Combine.pool E B l t := by
    ext i
    rw [Combine.mem_pool,Combine.mem_pool,hs t sub h i,eq t sub h]
  have first (t) (sub : t ⊆ rs) (h : ok t) :
      Combine.first D A l (by decide) t = Combine.first E B l (by decide) t := by
    unfold Combine.first
    rw [held t sub h]
  suffices ∀ t, t ⊆ rs → ok t →
      Combine.pick D A l (by decide) t = Combine.pick E B l (by decide) t from
    this rs (fun _ h => h) live
  intro t
  induction t using List.reverseRecOn with
  | nil => exact first []
  | append_singleton t r ih =>
    intro sub h
    have prev : t ⊆ rs := fun _ a => sub (List.mem_append_left _ a)
    have p := (closed'.2 _ _ h).1
    rw [Combine.pick_snoc,Combine.pick_snoc,first _ sub h,ih prev p,eq _ prev p,held _ sub h]

theorem initial_local (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey) (nb : Phase.DistLaws eb)
    (live : Legal rx ry rb z rs) (hx : Same dx ex rx O.1.1 rs) (hy : Same dy ey ry O.1.2 rs)
    (hb : Same db eb (fun r => some (rb r)) O.2 rs) :
    let q := initial mx my mb rx ry rb z O rs
    Known rx ry rb O rs q ∧ q = initial nx ny nb rx ry rb z O rs := by
  have same := picks (rs:=rs) (D:=By.dist dx dy db) (E:=By.dist ex ey eb)
    (A:=pool mx my mb rx ry rb z O) (B:=pool nx ny nb rx ry rb z O)
    (Legal rx ry rb z) (fun _ sub h => expenses mx my mb nx ny nb (O:=O)
      h (hx.restrict sub) (hy.restrict sub) (hb.restrict sub)) closed live
  let i := Combine.pick (By.dist dx dy db) (pool mx my mb rx ry rb z O)
    (fun _ => Legal rx ry rb z) (by decide) rs
  have cp := choices mx my mb nx ny nb (O:=O) live hx hy hb i
  exact ⟨cp.1,cp.2.trans (congrArg (fun j => pool nx ny nb rx ry rb z O j rs) same)⟩

private theorem seenx {x y : X} :
    x ∈ y :: rs.flatMap (fun r => (rx r).toList) ↔ Seen rx y rs x := by
  simp [Seen,List.mem_flatMap]

private theorem seenb {x y : Z} :
    x ∈ y :: rs.flatMap (fun r => [rb r]) ↔ Seen (fun r => some (rb r)) y rs x := by
  simp [Seen,List.mem_flatMap,eq_comm]

private theorem grid {v : By.State X Y Z} :
    InGrid (known (request rx ry rb) (pack O) rs) (pack v) ↔ Known rx ry rb O rs v := by
  constructor
  · intro h
    exact ⟨seenx.mp (h none),seenx.mp (h (some false)),seenb.mp (h (some true))⟩
  · intro h i
    rcases i with _|(_|_)
    · exact seenx.mpr h.1
    · exact seenx.mpr h.2.1
    · exact seenb.mpr h.2.2

private theorem local_copy (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey) (nb : Phase.DistLaws eb) :
    Local (request rx ry rb) (Legal rx ry rb z) (space dx dy db) (space ex ey eb)
      ((encoding dx dy db rx ry rb).lift (initial mx my mb rx ry rb z))
      ((encoding ex ey eb rx ry rb).lift (initial nx ny nb rx ry rb z)) := by
  intro o t live same
  let s := pack.symm o
  have hx : Same dx ex rx s.1.1 t :=
    fun a b ha hb => same none a (seenx.mpr ha) b (seenx.mpr hb)
  have hy : Same dy ey ry s.1.2 t :=
    fun a b ha hb => same (some false) a (seenx.mpr ha) b (seenx.mpr hb)
  have hz : Same db eb (fun r => some (rb r)) s.2 t :=
    fun a b ha hb => same (some true) a (seenb.mpr ha) b (seenb.mpr hb)
  obtain ⟨seen,eq⟩ := initial_local mx my mb nx ny nb (O:=s) live hx hy hz
  have visible := grid.mpr seen
  unfold s at visible
  rw [Equiv.apply_symm_apply] at visible
  exact ⟨visible,congrArg pack eq⟩

theorem invariant (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (nx : Phase.DistLaws ex) (ny : Phase.DistLaws ey) (nb : Phase.DistLaws eb)
    (live : Legal rx ry rb z rs) (hx : Same dx ex rx O.1.1 rs) (hy : Same dy ey ry O.1.2 rs)
    (hb : Same db eb (fun r => some (rb r)) O.2 rs) :
    let q := policy mx my mb rx ry rb z O rs
    Known rx ry rb O rs q ∧ q = policy nx ny nb rx ry rb z O rs := by
  have same : Agree (known (request rx ry rb) (pack O) rs)
      (space dx dy db) (space ex ey eb) := by
    intro i a ha b hb'
    rcases i with _|(_|_)
    · exact hx _ _ (seenx.mp ha) (seenx.mp hb')
    · exact hy _ _ (seenx.mp ha) (seenx.mp hb')
    · exact hb _ _ (seenb.mp ha) (seenb.mp hb')
  obtain ⟨seen,eq⟩ := remark_2_3 (law mx my mb) (law nx ny nb) closed available
    (local_copy mx my mb nx ny nb) lam (gamma (48 * 44800) (by norm_num)) (pack O) rs live same
  refine ⟨grid.mp ?_,congrArg pack.symm eq⟩
  unfold policy Encoding.replay
  simp only [Function.comp_apply]
  change InGrid _ (pack (pack.symm _))
  rw [Equiv.apply_symm_apply]
  exact seen

end Online.By.Lex
