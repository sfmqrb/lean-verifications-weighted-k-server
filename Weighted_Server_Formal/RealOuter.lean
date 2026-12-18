import RealWalkers
import Outer

/-! Lemma 4.3. C(t) is the total real movement up to time t.
A cheap link has charge at most C(t) − C(s). The two branches are the
nine-walker reduction and the width-two chain cover from ServerOuter. -/
noncomputable section
namespace RealSplice
open Transfer ServerCover ServerOuter ServerChains
namespace DirectOuter
variable {X I : Type} (D : Transfer.Dist X ℝ)

private theorem extend (a : ℝ) (f : Nat → X) (ts : List Nat) (x y : Nat) :
    amount D a f (ts ++ [x,y]) = amount D a f (ts ++ [x]) + a * D.d (f x) (f y) := by
  induction ts with
  | nil => simp [amount]
  | cons t us ih =>
    cases us with
    | nil => simp [amount]
    | cons u vs =>
      change a * D.d (f t) (f u) + amount D a f ((u::vs) ++ [x,y]) =
        a * D.d (f t) (f u) + amount D a f ((u::vs) ++ [x]) + _
      rw [ih,add_assoc]

private theorem tick (a : ℝ) (f : Nat → X) (t : Nat) :
    amount D a f (List.range (t+2)) =
    amount D a f (List.range (t+1)) + a * D.d (f t) (f (t+1)) := by
  rw [List.range_succ, List.range_succ,List.append_assoc]
  exact extend D a f _ _ _

private theorem nnPrice {a : ℝ} (ha : 0 ≤ a) (f : Nat → X) (ts : List Nat) :
    0 ≤ amount D a f ts := by
  induction ts with
  | nil => exact le_rfl
  | cons i ts ih =>
    cases ts with
    | nil => exact le_rfl
    | cons j ts => exact add_nonneg (mul_nonneg ha (distance_nonnegative D _ _)) ih

private theorem compare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : Nat → X) (n : Nat) :
    amount D a f (List.range n) ≤ amount D b f (List.range (n+1)) := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have mono (ts : List Nat) : amount D a f ts ≤ amount D b f ts := by
      induction ts with
      | nil => exact le_rfl
      | cons i ts ih =>
        cases ts with
        | nil => exact le_rfl
        | cons j ts => exact add_le_add (mul_le_mul_of_nonneg_right hab
            (distance_nonnegative D _ _)) ih
    rw [tick]
    exact (mono _).trans (le_add_of_nonneg_right
      (mul_nonneg (ha.trans hab) (distance_nonnegative D _ _)))

private theorem within {a : ℝ} (ha : 0 ≤ a) (f : Nat → X) {s t : Nat} (h : s ≤ t) :
    amount D a f (List.range (s+1)) + a * D.d (f s) (f t) ≤
      amount D a f (List.range (t+1)) := by
  induction h with
  | refl => simp [D.zero]
  | @step u _ ih =>
    have h := mul_le_mul_of_nonneg_left (D.tri (f s) (f u) (f (u+1))) ha
    rw [mul_add] at h
    rw [tick]
    linarith only [h,ih]

private theorem meet {a : ℝ} (ha : 0 ≤ a) (f g : Nat → X) {n : Nat}
    (eq : ∃ t ≤ n, f t = g t) :
    a * D.d (f n) (g n) ≤ amount D a f (List.range (n+1)) + amount D a g (List.range (n+1)) := by
  obtain ⟨t,ht,e⟩ := eq
  have hf := (le_add_of_nonneg_left (nnPrice D ha f _)).trans (within D ha f ht)
  have hg := (le_add_of_nonneg_left (nnPrice D ha g _)).trans (within D ha g ht)
  have h := mul_le_mul_of_nonneg_left (D.tri (f n) (f t) (g n)) ha
  rw [mul_add,D.sym (f n) (f t)] at h
  rw [e] at hf h
  exact h.trans (add_le_add hf hg)

private theorem sums {s t : List I} {f g : I → ℝ} (sub : s.Sublist t)
    (nn : ∀ i, 0 ≤ g i) (le : ∀ i, f i ≤ g i) : sumR s f ≤ sumR t g := by
  induction sub with
  | slnil => exact le_rfl
  | cons i _ ih => exact ih.trans (le_add_of_nonneg_left (nn i))
  | cons₂ i _ ih => exact add_le_add (le i) ih

private theorem component {s : List I} {f g : I → ℝ} {i : I} (hi : i ∈ s)
    (le : ∀ j, f j ≤ g j) {b : ℝ} (pay : f i + b ≤ g i) :
    sumR s f + b ≤ sumR s g := by
  induction s with
  | nil => simp at hi
  | cons j js ih =>
    simp only [sumR,List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hi with rfl|tail
    · have ha : sumR js f ≤ sumR js g := by
        clear ih hi
        induction js with
        | nil => exact le_rfl
        | cons k ks ih => exact add_le_add (le k) ih
      unfold sumR at ha
      linarith only [pay,ha]
    · linarith only [le j,ih tail]

def link (r : Nat → X) (C : Nat → ℝ) (a : ℝ) (s t : Nat) :=
  s ≤ t ∧ C s + a * D.d (r s) (r t) ≤ C t

private theorem order (r : Nat → X) (C : Nat → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Chron (link D r C a) where
  refl x := ⟨le_rfl,by simp [D.zero]⟩
  time h := h.1
  trans := by
    intro x y z h k
    have t := mul_le_mul_of_nonneg_left (D.tri (r x) (r y) (r z)) ha
    rw [mul_add] at t
    exact ⟨h.1.trans k.1,by linarith only [h.2,k.2,t]⟩

private theorem charge (r : Nat → X) (C : Nat → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (nn : ∀ t, 0 ≤ C t) (mono : Monotone C) (n : Nat) (c : Nat → Bool)
    (h : ∀ x ∈ List.range n, ∀ y ∈ List.range n, c x → c y → Comp (link D r C a) x y) :
    amount D a r ((List.range n).filter c) ≤ C n := by
  let S := (List.range n).filter c
  have ordered : S.Pairwise (link D r C a) := by
    have lt : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    obtain ⟨mx,cx⟩ := List.mem_filter.mp (show S[i] ∈ S from List.getElem_mem hi)
    obtain ⟨my,cy⟩ := List.mem_filter.mp (show S[j] ∈ S from List.getElem_mem hj)
    exact orient (order D r C ha) (List.pairwise_iff_getElem.mp lt _ _ hi hj ij).le
      (h _ mx _ my cx cy)
  have bound (x : Nat) (l : List Nat) (sort : (x::l).Pairwise (link D r C a))
      (mx : ∀ z ∈ x::l, z ≤ n) : C x + amount D a r (x::l) ≤ C n := by
    induction l generalizing x with
    | nil => simpa [amount] using mono (mx x (by simp))
    | cons y ys ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp sort
      have hxy := (head y (by simp)).2
      have hy := ih y tail (fun z hz => mx z (List.mem_cons_of_mem _ hz))
      rw [amount]
      linarith only [hxy,hy]
  have limit : ∀ z ∈ S, z ≤ n := fun _ hz => (List.mem_range.mp (List.mem_filter.mp hz).1).le
  change amount D a r S ≤ C n
  cases eqS : S with
  | nil => exact nn n
  | cons x l =>
    rw [eqS] at ordered limit
    exact (le_add_of_nonneg_left (nn x)).trans (bound x l ordered limit)

variable (p : I → Nat → Label → X) (n : Nat) {w v u : ℝ}
    (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u) (ids : List I) (r : Nat → X)

include hw wv vu in
private theorem allMeet (i j : I) (eq : ∀ a, ∃ t ≤ n, p i t a = p j t a) :
    terminal D p n w v u i j ≤ cost D p n w v u i + cost D p n w v u j := by
  have a := meet D hw (fun t => p i t .L) (fun t => p j t .L) (eq .L)
  have b := meet D (hw.trans wv) (fun t => p i t .H2) (fun t => p j t .H2) (eq .H2)
  have c := meet D ((hw.trans wv).trans vu) (fun t => p i t .H3) (fun t => p j t .H3) (eq .H3)
  unfold terminal cost
  linarith only [a,b,c]

include hw wv vu in
private theorem nnCost (i : I) : 0 ≤ cost D p n w v u i :=
  add_nonneg (add_nonneg (nnPrice D hw _ _) (nnPrice D (hw.trans wv) _ _))
    (nnPrice D ((hw.trans wv).trans vu) _ _)

include hw wv vu in
private theorem chooseEligible (allowed : Nat → Label → Prop) (hn : 0 < n) (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ¬terminal D p n w v u i j ≤ cost D p n w v u i + cost D p n w v u j)
    (serves : ∀ i ∈ ids, ∀ t ∈ List.range n, ∃ l, p i t l = r t ∧ allowed t l) :
    ∃ f : I → Nat → Label, Separated ids f ∧
      ∀ i ∈ ids, ∀ t ∈ List.range n, p i t (f i t) = r t ∧ allowed t (f i t) := by
  classical
  have choice : ∀ i t, ∃ l, i ∈ ids → t ∈ List.range n → p i t l = r t ∧ allowed t l := by
    intro i t
    by_cases hi : i ∈ ids
    · by_cases ht : t ∈ List.range n
      · obtain ⟨l, hl⟩ := serves i hi t ht
        exact ⟨l, fun _ _ => hl⟩
      · exact ⟨.L, fun _ h => False.elim (ht h)⟩
    · exact ⟨.L, fun h _ => False.elim (hi h)⟩
  let g := fun i t => Classical.choose (choice i t)
  let index := fun t => if t < n then t else 0
  have hit (i : I) (t : Nat) (hi : i ∈ ids) (ht : t ∈ List.range n) :
      p i t (g i t) = r t ∧ allowed t (g i t) := Classical.choose_spec (choice i t) hi ht
  have valid (t : Nat) : index t ∈ List.range n := by
    rw [List.mem_range]; unfold index; split <;> omega
  refine ⟨fun i t => g i (index t), ?_, ?_⟩
  · intro i hi j hj ne
    apply Classical.byContradiction
    intro bad
    apply sep i hi j hj ne
    apply allMeet D p n hw wv vu
    intro l
    have both : ∃ t, g i (index t) = l ∧ g j (index t) = l :=
      Classical.byContradiction (fun no => bad ⟨l,fun t h => no ⟨t,h⟩⟩)
    obtain ⟨t, hx, hy⟩ := both
    have x := hit i (index t) hi (valid t)
    have y := hit j (index t) hj (valid t)
    rw [hx] at x
    rw [hy] at y
    exact ⟨index t, Nat.le_of_lt (List.mem_range.mp (valid t)), x.1.trans y.1.symm⟩
  · intro i hi t ht
    have e : index t = t := if_pos (List.mem_range.mp ht)
    change p i t (g i (index t)) = r t ∧ allowed t (g i (index t))
    rw [e]
    exact hit i t hi ht

include hw wv vu in
private theorem choose (hn : 0 < n) (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ¬terminal D p n w v u i j ≤ cost D p n w v u i + cost D p n w v u j)
    (serves : ∀ i ∈ ids, ∀ t ∈ List.range n, ∃ l, p i t l = r t) :
    ∃ f : I → Nat → Label, Separated ids f ∧
      ∀ i ∈ ids, ∀ t ∈ List.range n, p i t (f i t) = r t := by
  have allowed : ∀ i ∈ ids, ∀ t ∈ List.range n, ∃ l, p i t l = r t ∧ True := by
    simpa only [and_true] using serves
  obtain ⟨f, h, hits⟩ := chooseEligible D p n hw wv vu ids r (fun _ _ => True) hn sep allowed
  exact ⟨f, h, fun i hi t ht => (hits i hi t ht).1⟩

open WeightedSplice (count good cover allCount)
private theorem frame_ok (ts : List Nat) {f : I → Nat → Label} {b c : Label} (all : AllThree Label.L b c)
    (serves : ∀ i ∈ ids, ∀ t ∈ ts, p i t (f i t) = r t)
    {g : List I} (sub : g.Sublist ids)
    (dropped : ∀ t, g.countP (atLabel f t c) ≤ 1)
    (t : Nat) (ht : t ∈ ts) : good g 1 (WalkerTransfer.walkers r (fun i t => p i t .L) (fun i t => p i t b) t) := by
  classical
  let ok := fun i => p i t Label.L = r t ∨ p i t b = r t
  have allH : count g (fun _ => True) = g.length := allCount (fun i _ => trivial)
  have h : count g (fun _ => True) ≤ count g ok + count g (fun i => f i t = c) := by
    apply WeightedSplice.cover
    intro i hi _
    have hx := serves i (sub.subset hi) t ht
    rcases all (f i t) with e|e|e
    · rw [e] at hx
      exact Or.inl (Or.inl hx)
    · rw [e] at hx
      exact Or.inl (Or.inr hx)
    · exact Or.inr e
  have few : count g (fun i => f i t = c) ≤ 1 := by
    apply Nat.le_trans _ (dropped t)
    apply List.countP_mono_left
    simp [atLabel]
  rw [allH] at h
  exact Nat.le_trans h (Nat.add_le_add_left few _)

include hw wv vu in
private theorem nine {f : I → Nat → Label} (h : Nine ids f)
    (hit : ∀ i ∈ ids, ∀ t ∈ List.range n, p i t (f i t) = r t) :
    ∃ c, route D n w v r c ≤ 14 * sumR ids (cost D p n w v u) := by
  obtain ⟨g,c,sub,len,heavy,dropped⟩ := h
  have pair : ∃ b, b ≠ Label.L ∧ AllThree Label.L b c := by
    cases c with
    | L => contradiction
    | H2 => exact ⟨Label.H3,by decide, by intro a; cases a <;> simp⟩
    | H3 => exact ⟨Label.H2,by decide, by intro a; cases a <;> simp⟩
  obtain ⟨b,nb,all⟩ := pair
  let l := fun i t => p i t Label.L
  let h := fun i t => p i t b
  obtain ⟨a,paid⟩ := weightedSplicing D g r l h n w v 1 hw wv (by omega)
    (frame_ok p ids r _ all hit sub dropped)
  refine ⟨a,paid.trans (mul_le_mul_of_nonneg_left
    (sums sub (nnCost D p n hw wv vu) ?_) (by norm_num))⟩
  intro i
  have light := compare D hw (le_refl w) (l i) n
  have v0 := hw.trans wv
  unfold cost
  cases b with
  | L => contradiction
  | H2 =>
    exact (add_le_add light (compare D v0 (le_refl v) (fun t => p i t .H2) n)).trans
      (le_add_of_nonneg_right (nnPrice D (v0.trans vu) _ _))
  | H3 =>
    exact add_le_add (light.trans (le_add_of_nonneg_right (nnPrice D v0 _ _)))
      (compare D v0 vu (fun t => p i t .H3) n)

private def weight (w v u : ℝ) : Label → ℝ
  | .L => w
  | .H2 => v
  | .H3 => u

include hw wv vu in
private theorem own {s t : Nat} (st : s ≤ t) (i : I) (a : Label) :
    cost D p s w v u i + weight w v u a * D.d (p i s a) (p i t a) ≤ cost D p t w v u i := by
  have hv := hw.trans wv
  have hu := hv.trans vu
  have a1 := within D hw (fun k => p i k .L) st
  have a2 := within D hv (fun k => p i k .H2) st
  have a3 := within D hu (fun k => p i k .H3) st
  have l1 := mul_nonneg hw (distance_nonnegative D (p i s .L) (p i t .L))
  have l2 := mul_nonneg hv (distance_nonnegative D (p i s .H2) (p i t .H2))
  have l3 := mul_nonneg hu (distance_nonnegative D (p i s .H3) (p i t .H3))
  unfold cost
  cases a <;> simp only [weight] <;> linarith only [a1,a2,a3,l1,l2,l3]

include hw wv vu in
private theorem inc {s t : Nat} (st : s ≤ t) (i : I) :
    cost D p s w v u i ≤ cost D p t w v u i :=
  (le_add_of_nonneg_right (mul_nonneg hw (distance_nonnegative D _ _))).trans
    (own D p hw wv vu st i .L)

end DirectOuter
open DirectOuter
variable {X I : Type} (D : Transfer.Dist X ℝ)
/-- Strict endpoint separation and the trajectories suffice. At time n
the trajectories record the final states after any terminal moves. -/
theorem splice21 (p : I → Nat → Label → X) (n : Nat) (w v u : ℝ)
    (ids : List I) (r : Nat → X) (nd : ids.Nodup) (many : 21 ≤ ids.length)
    (hw : 0 ≤ w) (wv : w ≤ v) (vu : v ≤ u)
    (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j →
      ¬terminal D p n w v u i j ≤ cost D p n w v u i + cost D p n w v u j)
    (serve : ∀ i ∈ ids, ∀ t ∈ List.range n, ∃ l, p i t l = r t) :
    ∃ c, route D n w v r c ≤ 14 * sumR ids (cost D p n w v u) := by
  let C := fun s => sumR ids (cost D p s w v u)
  have nn (s : Nat) : 0 ≤ C s :=
    sums (f:=fun _ => 0) (List.nil_sublist _) (nnCost D p s hw wv vu) (nnCost D p s hw wv vu)
  have mono : Monotone C :=
    fun _ t h => sums (.refl _) (nnCost D p t hw wv vu) (inc D p hw wv vu h)
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => false,?_⟩
    simp only [route,List.range_zero,List.filter_nil,amount,zero_add]
    exact mul_nonneg (by norm_num) (nn 0)
  obtain ⟨f,ind,hit⟩ := DirectOuter.choose D p n hw wv vu ids r (by omega) sep serve
  have pay (i : I) (hi : i ∈ ids) (a : Label) {s t : Nat} (h : s ≤ t) :
      C s + weight w v u a * D.d (p i s a) (p i t a) ≤ C t :=
    component hi (inc D p hw wv vu h) (own D p hw wv vu h i a)
  have leLink (a b : ℝ) (h : a ≤ b) (x y : Nat)
      (q : link D r C b x y) : link D r C a x y :=
    ⟨q.1,(add_le_add (le_refl (C x)) (mul_le_mul_of_nonneg_right h (distance_nonnegative D (r x) (r y)))).trans q.2⟩
  have same (x : Nat) (hx : x ∈ List.range n) (y : Nat) (hy : y ∈ List.range n)
      (i : I) (hi : i ∈ ids) (eq : f i x = f i y) :
      Comp (link D r C (weight w v u (f i x))) x y := by
    let a := f i x
    have ax : p i x a = r x := hit i hi _ hx
    have ay : p i y a = r y := by simp [a,eq,hit i hi y hy]
    rcases Nat.le_total x y with xy|yx
    · exact Or.inl ⟨xy,by rw [←ax,←ay]; exact pay i hi a xy⟩
    · exact Or.inr ⟨yx,by rw [←ax,←ay]; exact pay i hi a yx⟩
  have force (q : ℝ) (x : Nat) (hx : x ∈ List.range n) (y : Nat) (hy : y ∈ List.range n)
      (inc : ¬Comp (link D r C q) x y) (i : I) (hi : i ∈ ids)
      (eq : f i x = f i y) (wt : q ≤ weight w v u (f i x)) : False := by
    rcases same x hx y hy i hi eq with h|h
    · exact inc (Or.inl (leLink _ _ wt _ _ h))
    · exact inc (Or.inr (leLink _ _ wt _ _ h))
  have light : ∀ x ∈ List.range n, ∀ y ∈ List.range n,
      ¬Comp (link D r C w) x y → Conflict ids f x y := by
    intro x hx y hy h i hi eq
    apply force w x hx y hy h i hi eq
    cases f i x <;> simp only [weight] <;> linarith only [wv,vu]
  have heavy : ∀ x ∈ List.range n, ∀ y ∈ List.range n,
      ¬Comp (link D r C v) x y → NoSharedHeavy ids f x y := by
    intro x hx y hy h i hi eq
    cases value : f i x with
    | L => rfl
    | H2 => exact False.elim (force v x hx y hy h i hi eq (by simp [value,weight]))
    | H3 => exact False.elim (force v x hx y hy h i hi eq (by simp [value,weight,vu]))
  rcases assignment nd ind many (order D r C (hw.trans wv)) (order D r C hw)
    (leLink _ _ wv) light heavy with h|⟨c,hc,lc⟩
  · exact nine D p n hw wv vu ids r h hit
  refine ⟨c,?_⟩
  have paidH := charge D r C (hw.trans wv) nn mono n c hc
  have paidL := charge D r C hw nn mono n (fun t => !(c t)) (by
    intro x hx y hy cx cy
    exact lc x hx y hy (by simpa using cx) (by simpa using cy))
  unfold route
  exact (add_le_add paidL paidH).trans (show C n + C n ≤ 14 * C n by linarith only [nn n])

end RealSplice
