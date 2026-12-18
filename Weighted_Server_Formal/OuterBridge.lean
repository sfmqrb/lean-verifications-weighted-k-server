import PairBridge
import Journey

/-!
Lemma 4.3 for the actual phase-path notion of optimal free-start work.
The terminal move is included in distances and in all input prices.
The returned path is legal for the original sequence with no prescribed start.
-/
noncomputable section
namespace PairBridge
open ServerCover

variable {S X T : Type} (D : Transfer.Dist X ℝ) (w v u : ℝ)

theorem length_walk (d : S → S → ℝ) (x : S) (ts : List S) :
    length d (x::ts) = Online.walk d x ts := by
  induction ts generalizing x with
  | nil => rfl
  | cons y ys ih => rw [length,Online.walk,ih]

theorem length_drop {d : S → S → ℝ} (law : Phase.DistLaws d) (x : S) (ts : List S) :
    length d ts ≤ Online.walk d x ts := by
  cases ts with
  | nil => exact le_rfl
  | cons y ys => rw [length_walk, Online.walk]; exact le_add_of_nonneg_left (law.nn x y)

theorem length_three (s : List (State X)) :
    length (three D w v u) s =
      length (fun x y => w * D.d x y) (s.map fun t => t .L) +
      length (fun x y => v * D.d x y) (s.map fun t => t .H2) +
      length (fun x y => u * D.d x y) (s.map fun t => t .H3) := by
  induction s with
  | nil => simp [length]
  | cons x xs ih =>
    cases xs with
    | nil => simp [length]
    | cons y ys =>
      rw [length,ih]
      simp only [List.map_cons,length,three]
      ring

theorem length_cost (p : T → Nat → State X) (n : Nat) (i : T) :
    length (three D w v u) ((List.range (n+1)).map (p i)) =
      Transfer.cost D p n w v u i := by
  rw [length_three]
  simp only [List.map_map,Function.comp_def,length_map,Transfer.cost]

theorem range_get (rs : List X) (x : X) :
    (List.range rs.length).map (fun i => rs.getD i x) = rs := by
  refine List.ext_getElem (by simp) ?_
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

theorem range_sum (f : Nat → ℝ) (n : Nat) :
    Transfer.sumR (List.range n) f = Phase.sum f n := by
  have append (ts us : List Nat) :
      Transfer.sumR (ts ++ us) f = Transfer.sumR ts f + Transfer.sumR us f := by
    induction ts with
    | nil => simp [Transfer.sumR]
    | cons i ts ih =>
      simp only [List.cons_append, Transfer.sumR, List.foldr_cons] at ih ⊢
      rw [ih,add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,append,ih,Phase.sum]
    simp [Transfer.sumR]

theorem range_sum_mono {f g : Nat → ℝ} {n : Nat} (h : ∀ i, f i ≤ g i) :
    Transfer.sumR (List.range n) f ≤ Phase.sum g n := by
  rw [range_sum]
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_le_add ih (h n)

theorem states {d : S → S → ℝ} {hit : X → S → Prop} {rs : List X} {F : S → ℝ}
    (law : Phase.DistLaws d) (free : Phase.FreeWork d (rs.map hit) F) (z : Nat → S) :
    ∃ p : Nat → Nat → S,
      (∀ i t (ht : t < rs.length), hit rs[t] (p i t)) ∧
      (∀ i, p i rs.length = z i) ∧
      ∀ i, length d ((List.range (rs.length+1)).map (p i)) ≤ F (z i) := by
  classical
  have one (i : Nat) : ∃ p : Nat → S, (∀ t (ht : t < rs.length), hit rs[t] (p t)) ∧
      p rs.length = z i ∧ length d ((List.range (rs.length+1)).map p) ≤ F (z i) := by
    obtain ⟨O,h⟩ := (free (z i)).1
    obtain ⟨q,hq,pay⟩ := Online.path_states law h
    let p := fun t => if t = rs.length then z i else q t
    refine ⟨p,?_,by simp [p],?_⟩
    · intro t ht
      simpa [p,ht.ne] using hq t ht
    · have same : (List.range rs.length).map p = (List.range rs.length).map q :=
        List.map_congr_left (fun t ht => if_neg (List.mem_range.mp ht).ne)
      rw [List.range_succ,List.map_append,same]
      simpa [p] using (length_drop law O _).trans pay
  choose p hp e le using one
  exact ⟨p,hp,e,le⟩

theorem trajectories {hit : X → State X → Prop} {rs : List X} {F : State X → ℝ}
    (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)
    (free : Phase.FreeWork (three D w v u) (rs.map hit) F)
    (z : Nat → State X) :
    ∃ p : Nat → Nat → State X,
      (∀ i t (ht : t < rs.length), hit rs[t] (p i t)) ∧
      (∀ i, p i rs.length = z i) ∧
      ∀ i, Transfer.cost D p rs.length w v u i ≤ F (z i) := by
  obtain ⟨p,serv,e,le⟩ := states
    (three_laws D w v u hw (hw.trans wv) ((hw.trans wv).trans vu)) free z
  refine ⟨p,serv,e,fun i => ?_⟩
  rw [←length_cost]
  exact le i

theorem splice21 {rs : List X} {F : State X → ℝ} {z : Nat → State X}
    (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)
    (free : Phase.FreeWork (three D w v u) (rs.map Online.serves) F)
    (ind : Phase.Independent (three D w v u) F z 21) :
    ∃ O e P, Phase.Path (two D w v) O (rs.map Online.serves) e P ∧
      P ≤ 14 * Phase.sum (fun i => F (z i)) 21 := by
  obtain ⟨p,serv,e,le⟩ := trajectories D w v u hw wv vu free z
  let a := z 0 .L
  let r := fun t => rs.getD t a
  obtain ⟨c,hc⟩ := RealSplice.splice21 D p rs.length w v u (List.range 21) r
    List.nodup_range (by simp) hw wv vu (by
      intro i hi j hj ne bad
      apply ind i j (List.mem_range.mp hi) (List.mem_range.mp hj) ne
      have eq : Transfer.terminal D p rs.length w v u i j = three D w v u (z i) (z j) := by
        simp only [Transfer.terminal,e,three]
      rw [eq] at bad
      exact bad.trans (add_le_add (le i) (le j))) (by
      intro i _ t ht
      have h := List.mem_range.mp ht
      simpa [r,List.getElem?_eq_getElem h,Online.serves] using serv i t h)
  obtain ⟨O,E,path⟩ := pair_path D w v rs.length r c
  have orig : (List.range rs.length).map r = rs := range_get rs a
  rw [orig] at path
  exact ⟨O,E,_,path,hc.trans (mul_le_mul_of_nonneg_left (range_sum_mono le) (by norm_num))⟩

theorem splice21_cost {rs : List X} {F : State X → ℝ} {z : Nat → State X} {β : ℝ}
    (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)
    (free : Phase.FreeWork (three D w v u) (rs.map Online.serves) F)
    (ind : Phase.Independent (three D w v u) F z 21)
    (bench : Online.freeCost (two D w v) Online.serves rs β) :
    β ≤ 14 * Phase.sum (fun i => F (z i)) 21 := by
  obtain ⟨O,e,P,path,pay⟩ := splice21 D w v u hw wv vu free ind
  exact (bench.2 O e P path).trans pay

end PairBridge
