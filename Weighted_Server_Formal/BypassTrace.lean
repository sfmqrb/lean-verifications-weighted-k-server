import BitMerge
import Pair

/-!
The three endpoint witnesses are actual free-start paths, including
their terminal moves. Mark each bit service and apply two-coordinate
splicing at the times left over. The result below chooses a single slot
and a single mask, independent of the subsequent fixed-start optimum.
-/
noncomputable section
namespace Online.By
open scoped NNReal Classical
variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
variable {x : ℕ → Option X} {y : ℕ → Option Y} {b : ℕ → Z} {z : Z}
variable {ts : List ℕ} {o e : State X Y Z} {t : ℝ}

structure Trace (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ)
    (x : ℕ → Option X) (y : ℕ → Option Y) (b : ℕ → Z)
    (ts : List ℕ) (O e : State X Y Z) (t : ℝ) where
  Xp : ℕ → X
  Yp : ℕ → Y
  Bp : ℕ → Z
  serves : ∀ i ∈ ts, (x i = some (Xp i) ∨ y i = some (Yp i)) ∨ b i = Bp i
  lastX : ∀ i, i ∉ ts → Xp i = e.1.1
  lastY : ∀ i, i ∉ ts → Yp i = e.1.2
  price : walk dx O.1.1 (ts.map Xp ++ [e.1.1]) + walk dy O.1.2 (ts.map Yp ++ [e.1.2]) +
    walk db O.2 (ts.map Bp ++ [e.2]) ≤ t

theorem extract (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    {n : ℕ} (h : Phase.Path (dist dx dy db) o ((List.range n).map (hit x y b)) e t) :
    Nonempty (Trace dx dy db x y b (List.range n) o e t) := by
  obtain ⟨p,served,price⟩ := path_states (metric mx my mb) h
  let q (i) := if i < n then p i else e
  have eq : (List.range n).map q = (List.range n).map p := by
    apply List.map_congr_left
    intro i hi
    exact if_pos (List.mem_range.mp hi)
  change walk (Pair.dist (Pair.dist dx dy) db) o _ ≤ t at price
  rw [List.length_range,←eq,Pair.walk_pair,Pair.walk_pair] at price
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def] at price
  refine ⟨⟨fun i => (q i).1.1,fun i => (q i).1.2,fun i => (q i).2,?_,?_,?_,price⟩⟩
  · intro i hi
    have hl := List.mem_range.mp hi
    simpa [q,hl,hit] using served i (by simpa using hl)
  · intro i hi
    dsimp only
    rw [show q i = e from if_neg (fun h => hi (List.mem_range.mpr h))]
  · intro i hi
    dsimp only
    rw [show q i = e from if_neg (fun h => hi (List.mem_range.mpr h))]

def Tokens (x : ℕ → Option X) (y : ℕ → Option Y) (b : ℕ → Z) (z : Z) (ts : List ℕ) :=
  ∀ i ∈ ts, (x i = none ∧ y i = none) ↔ b i = z

def isBit (b p : ℕ → Z) (i : ℕ) := decide (b i = p i)

theorem bypass_length {T : Type} (mx : Phase.DistLaws dx) (l : List T) (f : T → X) :
    (↑(Bypass.len (Pair.liftD mx) f l) : ℝ) = freeLen dx (l.map f) := by
  rw [← Bypass.travelMap]
  cases l with
  | nil => rfl
  | cons t l => exact Pair.itinerary_coe mx _ _

theorem walk_shortcut (mx : Phase.DistLaws dx) {u v : List X} (O : X) (h : u.Sublist v) :
    walk dx O u ≤ walk dx O v := by
  rw [←Pair.itinerary_coe mx,←Pair.itinerary_coe mx]
  exact NNReal.coe_le_coe.mpr (Bypass.shortcut _ _ (h.cons₂ O))

theorem take_sub (f : ℕ → X) {g : ℕ → X} {p : ℕ → Bool}
    (h : ∀ i ∈ ts, p i = true → f i = g i) : (take f p ts).Sublist (ts.map g) := by
  have eq : take f p ts = (ts.filter p).map g :=
    List.map_congr_left (fun i hi => h i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2)
  rw [eq]
  exact List.filter_sublist.map _

theorem bit_sub (b p : ℕ → Z) (ts : List ℕ) :
    (take b (isBit b p) ts).Sublist (ts.map p) :=
  take_sub _ (fun _ _ h => of_decide_eq_true h)

theorem free_quote (mx : Phase.DistLaws dx) (O e : X) {u v : List X} (h : u.Sublist v) :
    freeLen dx u ≤ walk dx O (v ++ [e]) := by
  have q : freeLen dx u ≤ walk dx O u := by
    cases u with
    | nil => exact le_rfl
    | cons a u => exact le_add_of_nonneg_left (mx.nn _ _)
  exact q.trans ((walk_shortcut mx O h).trans (Pair.walk_drop_end mx _ _ _))

namespace Trace
variable {o' e' : State X Y Z} {t' : ℝ}

theorem forced (a : Trace dx dy db x y b ts o e t) (legal : Tokens x y b z ts) :
    Forced b z (isBit b a.Bp) ts := by
  intro i hi h
  obtain ⟨hx,hy⟩ := (legal i hi).mpr h
  exact decide_eq_true ((a.serves i hi).resolve_left (by simp [hx,hy]))

def slots (a : Trace dx dy db x y b ts o e t) (i : ℕ) := (a.Xp i,a.Yp i)

def req (x : ℕ → Option X) (y : ℕ → Option Y) : (i : Bool) → ℕ → Option (Pair.Slots X Y i)
  | false => x
  | true => y

theorem labels (a : Trace dx dy db x y b ts o e t) {p : ℕ → Bool}
    (holds : ∀ i, isBit b a.Bp i = true → p i = true) :
    ∃ f, Bypass.Serves (req x y) (Pair.coords a.slots)
      (fun i => i ∈ ts.filter (fun j => !(p j))) f := by
  refine ⟨fun i => if x i = some (a.Xp i) then false else true,?_⟩
  intro i hi
  obtain ⟨ti,no⟩ := List.mem_filter.mp hi
  have off : b i ≠ a.Bp i := fun h => by
    have hh := holds i (decide_eq_true h)
    simp [hh] at no
  dsimp only
  by_cases h : x i = some (a.Xp i)
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact ((a.serves i ti).resolve_right off).resolve_left h

private theorem paired (mx : Phase.DistLaws dx) {f g : ℕ → X} (O U e v : X)
    (i : ℕ) (h : f i = g i)
    (inF : f i ∈ ts.map f ++ [e]) (inG : g i ∈ ts.map g ++ [v]) :
    dx e v ≤ walk dx O (ts.map f ++ [e]) + walk dx U (ts.map g ++ [v]) := by
  have a := Pair.walk_visit_end mx O _ _ _ inF
  have b := Pair.walk_visit_end mx U _ _ _ inG
  rw [h] at a
  exact (mx.tri _ (g i) _).trans (add_le_add ((mx.sym _ _).le.trans a) b)

private theorem contains {f : ℕ → X} {w : X} (e : ∀ i, i ∉ ts → f i = w) (i : ℕ) :
    f i ∈ ts.map f ++ [w] := by
  by_cases h : i ∈ ts
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,h,rfl⟩))
  · exact List.mem_append.mpr (.inr (by simp [e i h]))

theorem separated (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (a : Trace dx dy db x y b ts o e t) (a' : Trace dx dy db x y b ts o' e' t')
    (legal : Tokens x y b z ts) (reset : ∃ i ∈ ts, b i = z)
    (far : ¬ dist dx dy db e e' ≤ t + t') :
    Bypass.Separated (Pair.coords a.slots) (Pair.coords a'.slots) := by
  by_contra fail
  have meets : ∀ i, ∃ k, Pair.coords a.slots i k = Pair.coords a'.slots i k := by
    intro i
    by_contra! h
    exact fail ⟨i,h⟩
  obtain ⟨i,hi⟩ := meets false
  obtain ⟨j,hj⟩ := meets true
  obtain ⟨k,hk,eq⟩ := reset
  have h : a.Bp k = a'.Bp k := (of_decide_eq_true (a.forced legal k hk eq)).symm.trans
    (of_decide_eq_true (a'.forced legal k hk eq))
  have px := paired mx o.1.1 o'.1.1 _ _ i (f:=a.Xp) (g:=a'.Xp) hi
    (contains a.lastX i) (contains a'.lastX i)
  have py := paired my o.1.2 o'.1.2 _ _ j (f:=a.Yp) (g:=a'.Yp) hj
    (contains a.lastY j) (contains a'.lastY j)
  have pb := paired mb o.2 o'.2 e.2 e'.2 k (f:=a.Bp) (g:=a'.Bp) (ts:=ts) h
    (List.mem_append_left _ (List.mem_map_of_mem hk))
    (List.mem_append_left _ (List.mem_map_of_mem hk))
  apply far
  unfold dist
  linarith only [px,py,pb,a.price,a'.price]

def boundX (a : Trace dx dy db x y b ts o e t) := walk dx o.1.1 (ts.map a.Xp ++ [e.1.1])
def boundY (a : Trace dx dy db x y b ts o e t) := walk dy o.1.2 (ts.map a.Yp ++ [e.1.2])
def boundB (a : Trace dx dy db x y b ts o e t) := walk db o.2 (ts.map a.Bp ++ [e.2])

theorem total (a : Trace dx dy db x y b ts o e t) : a.boundX + a.boundY + a.boundB ≤ t := a.price

theorem bit_charge (mb : Phase.DistLaws db) (a : Trace dx dy db x y b ts o e t) :
    freeLen db (take b (isBit b a.Bp) ts) ≤ a.boundB :=
  free_quote mb _ _ (bit_sub b a.Bp ts)
end Trace

def Partial (dx : X → X → ℝ) (db : Z → Z → ℝ) (x : ℕ → Option X) (b : ℕ → Z)
    (ts : List ℕ) (p : ℕ → Bool) (t : ℝ) :=
  ∃ f : ℕ → X, (∀ i ∈ ts, p i = false → x i = some (f i)) ∧
    freeLen dx (take f (fun i => !(p i)) ts) + freeLen db (take b p ts) ≤ t

/-- Reassemble a fixed slot and a bit using only the three independent
solutions. The choice of slot can be made before seeing any fixed-start
comparator. -/
theorem splice {o₂ o₃ e₂ e₃ : State X Y Z} {u v : ℝ}
    (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db)
    (a : Trace dx dy db x y b ts o e t)
    (f : Trace dx dy db x y b ts o₂ e₂ u)
    (g : Trace dx dy db x y b ts o₃ e₃ v)
    (legal : Tokens x y b z ts) (chain : Pattern b z ts) (reset : ∃ i ∈ ts, b i = z)
    (af : ¬ dist dx dy db e e₂ ≤ t + u)
    (ag : ¬ dist dx dy db e e₃ ≤ t + v)
    (fg : ¬ dist dx dy db e₂ e₃ ≤ u + v) :
    ∃ p, Forced b z p ts ∧ (Partial dx db x b ts p (t+u+v) ∨ Partial dy db y b ts p (t+u+v)) := by
  let pa := isBit b a.Bp
  let pf := isBit b f.Bp
  let pg := isBit b g.Bp
  let p := joinB (joinB pa pf) pg
  have fa : Forced b z pa ts := a.forced legal
  have ff : Forced b z pf ts := f.forced legal
  have fg' : Forced b z pg ts := g.forced legal
  have bit : freeLen db (take b p ts) ≤ a.boundB + f.boundB + g.boundB := by
    apply (merge mb chain (fa.join pf) fg' reset).1.trans
    exact add_le_add ((merge mb chain fa ff reset).1.trans
      (add_le_add (a.bit_charge mb) (f.bit_charge mb))) (g.bit_charge mb)
  have labelA : ∀ i, pa i = true → p i = true := by intro i h; simp [p,joinB,h]
  have labelF : ∀ i, pf i = true → p i = true := by intro i h; simp [p,joinB,h]
  have labelG : ∀ i, pg i = true → p i = true := by intro i h; simp [p,joinB,h]
  obtain ⟨_,ha⟩ := a.labels labelA
  obtain ⟨_,hf⟩ := f.labels labelF
  obtain ⟨_,hg⟩ := g.labels labelG
  obtain ⟨i,r,hr,price⟩ := Bypass.twoCoordinateSplicing (Pair.slotsD mx my)
    (ts.filter (fun j => !(p j))) ts List.filter_sublist ha hf hg
    (Trace.separated mx my mb a f legal reset af)
    (Trace.separated mx my mb a g legal reset ag)
    (Trace.separated mx my mb f g legal reset fg)
  refine ⟨p,(fa.join pf).join pg,?_⟩
  have cost := NNReal.coe_le_coe.mpr price
  rw [NNReal.coe_add,NNReal.coe_add] at cost
  have full : a.boundX + a.boundY + a.boundB + (f.boundX + f.boundY + f.boundB) +
      (g.boundX + g.boundY + g.boundB) ≤ t+u+v :=
    add_le_add (add_le_add a.total f.total) g.total
  cases i with
  | false =>
    refine Or.inl ⟨r,fun j hj off => hr j (List.mem_filter.mpr ⟨hj,by simp [off]⟩),?_⟩
    change (↑(Bypass.len (Pair.liftD mx) r (ts.filter (fun i => !(p i)))) : ℝ) ≤
      (↑(Bypass.len (Pair.liftD mx) a.Xp ts) : ℝ) + (↑(Bypass.len (Pair.liftD mx) f.Xp ts) : ℝ) +
      (↑(Bypass.len (Pair.liftD mx) g.Xp ts) : ℝ) at cost
    simp only [bypass_length] at cost
    have bound : freeLen dx (take r (fun i => !(p i)) ts) ≤ a.boundX + f.boundX + g.boundX :=
      cost.trans (add_le_add (add_le_add (free_quote mx _ _ (List.Sublist.refl _))
        (free_quote mx _ _ (List.Sublist.refl _))) (free_quote mx _ _ (List.Sublist.refl _)))
    apply le_trans _ full
    have h : 0 ≤ a.boundY + f.boundY + g.boundY := add_nonneg
      (add_nonneg (walk_nonneg my _ _) (walk_nonneg my _ _)) (walk_nonneg my _ _)
    linarith only [bound,bit,h]
  | true =>
    refine Or.inr ⟨r,fun j hj off => hr j (List.mem_filter.mpr ⟨hj,by simp [off]⟩),?_⟩
    change (↑(Bypass.len (Pair.liftD my) r (ts.filter (fun i => !(p i)))) : ℝ) ≤
      (↑(Bypass.len (Pair.liftD my) a.Yp ts) : ℝ) + (↑(Bypass.len (Pair.liftD my) f.Yp ts) : ℝ) +
      (↑(Bypass.len (Pair.liftD my) g.Yp ts) : ℝ) at cost
    simp only [bypass_length] at cost
    have bound : freeLen dy (take r (fun i => !(p i)) ts) ≤ a.boundY + f.boundY + g.boundY :=
      cost.trans (add_le_add (add_le_add (free_quote my _ _ (List.Sublist.refl _))
        (free_quote my _ _ (List.Sublist.refl _))) (free_quote my _ _ (List.Sublist.refl _)))
    apply le_trans _ full
    have h : 0 ≤ a.boundX + f.boundX + g.boundX := add_nonneg
      (add_nonneg (walk_nonneg mx _ _) (walk_nonneg mx _ _)) (walk_nonneg mx _ _)
    linarith only [bound,bit,h]

end Online.By
