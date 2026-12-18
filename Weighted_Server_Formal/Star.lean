import StarMetric
import Lazy

/-!
The bypass theorem with the paper's gap numbers, arbitrary eligible
nonempty subsets of two slots, and a price function on the leaves.
Changing any collection of still hidden prices leaves the response to
the prefix unchanged.
-/

noncomputable section
namespace Online.Star

inductive Mask where
  | left | right | both

inductive Request (X : Type) where
  | reset (g : ℕ)
  | ask (g : ℕ) (x : X) (mask : Mask)

variable {X : Type}

def left : Request X → Option X
  | .reset _ | .ask _ _ .right => none
  | .ask _ x _ => some x

def right : Request X → Option X
  | .reset _ | .ask _ _ .left => none
  | .ask _ x _ => some x

def bit : Request X → Option ℕ
  | .reset _ => none
  | .ask g _ _ => some g

/-- Before the first reset the current gap is absent. Thereafter a word
can stop, issue an A-request for that gap, or reset to the next gap. -/
inductive Full : Option ℕ → List (Request X) → Prop where
  | done (g) : Full (some g) []
  | first {rs} : Full (some 0) rs → Full none (.reset 0 :: rs)
  | next {rs g} : Full (some (g+1)) rs → Full (some g) (.reset (g+1) :: rs)
  | ask {rs g} (x : X) (m) : Full (some g) rs → Full (some g) (.ask g x m :: rs)

def Segment (rs : List (Request X)) := ∃ p q, Full none (p ++ rs ++ q)

abbrev Input (X : Type) := Request X × Point
abbrev Config (X : Type) := By.State X X (Option ℕ)
abbrev Lifted (X : Type) := By.State X X Point

def observe (b : ℕ → Price) (r : Request X) : Input X := (r,embed b (bit r))
def encode (b : ℕ → Price) (s : Config X) : Lifted X := (s.1,embed b s.2)
def decode (s : Lifted X) : Config X := (s.1,forget s.2)

def serve : Request X → Config X → Prop := By.hit left right bit
def hit : Input X → Lifted X → Prop := By.hit (left ∘ Prod.fst) (right ∘ Prod.fst) Prod.snd
def admissible : List (Input X) → Prop :=
  By.Legal (left ∘ Prod.fst) (right ∘ Prod.fst) Prod.snd none

private theorem pattern {p : Option ℕ} {rs : List (Request X)} (h : Full p rs) :
    rs.Chain' (fun r s => bit r = none ∨ bit s = none ∨ bit r = bit s) ∧
    ∀ r ∈ rs.head?, bit r = none ∨ bit r = p := by
  induction h with
  | done => simp
  | first _ ih => exact ⟨List.chain'_cons'.mpr ⟨fun _ _ => Or.inl rfl,ih.1⟩,by simp [bit]⟩
  | next _ ih => exact ⟨List.chain'_cons'.mpr ⟨fun _ _ => Or.inl rfl,ih.1⟩,by simp [bit]⟩
  | ask x m _ ih =>
    refine ⟨List.chain'_cons'.mpr ⟨?_,ih.1⟩,by simp [bit]⟩
    intro r hr
    exact Or.inr ((ih.2 r hr).imp_right Eq.symm)

theorem observed (b : ℕ → Price) {rs : List (Request X)} (s : Segment rs) :
    admissible (rs.map (observe b)) := by
  refine ⟨?_,(List.chain'_map _).mpr ?_⟩
  · intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    cases t with
    | reset => simp [observe,left,right,embed,bit]
    | ask g x m => cases m <;> simp [observe,left,right,embed,bit]
  · obtain ⟨p,q,h⟩ := s
    apply ((pattern h).1.left_of_append.right_of_append).imp
    intro r t hrt
    rcases hrt with e|e|e
    · exact Or.inl (congrArg (embed b) e)
    · exact Or.inr (Or.inl (congrArg (embed b) e))
    · exact Or.inr (Or.inr (congrArg (embed b) e))

theorem prev_segment {rs : List (Request X)} {r : Request X} (s : Segment (rs ++ [r])) :
    Segment rs := by
  obtain ⟨p,q,h⟩ := s
  exact ⟨p,r::q,by simpa only [List.append_assoc,List.singleton_append] using h⟩

theorem transfer (b : ℕ → Price) {r : Request X} {y : Lifted X} (h : hit (observe b r) y) :
    serve r (decode y) := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr ((forget_embed b _).symm.trans (congrArg forget h))

variable {dx dy : X → X → ℝ}

theorem lift_cost (dx dy : X → X → ℝ) (b : ℕ → Price) (x y : Config X) :
    By.dist dx dy metric (encode b x) (encode b y) = By.dist dx dy (distance b) x y := by
  simp [By.dist,encode,isometry]

theorem lift_path (dx dy : X → X → ℝ) (b : ℕ → Price) (O : Config X)
    {rs : List (Request X)} {cs : List (Config X)} (h : List.Forall₂ serve rs cs) :
    ∃ e, Phase.Path (By.dist dx dy metric) (encode b O) ((rs.map (observe b)).map hit) e
      (walk (By.dist dx dy (distance b)) O cs) := by
  induction h generalizing O with
  | nil => exact ⟨_,.idle _⟩
  | @cons r x rs cs served _ ih =>
    obtain ⟨e,path⟩ := ih x
    have cover : hit (observe b r) (encode b x) := served.imp_right (congrArg (embed b))
    rw [walk,← lift_cost]
    exact ⟨e,.move (.hit cover path)⟩


/-- Uniformity with respect to hidden prices. Prices are revealed by an
initial bit at a leaf, or by an A-request naming that leaf. A reset bearing
a gap number never reveals its leaf price. -/
def Hidden (A : (ℕ → Price) → Config X → Strategy (Request X) (Config X)) :=
  ∀ b b' O rs, (∀ g, O.2 = some g → b g = b' g) →
    (∀ r ∈ rs, ∀ g, bit r = some g → b g = b' g) → A b O rs = A b' O rs

private theorem same {b b' : ℕ → Price} {p : Option ℕ} (h : ∀ i, p = some i → b i = b' i) :
    embed b p = embed b' p := by
  cases p with
  | none => rfl
  | some i => simp [embed,h i rfl]

private theorem unprice {b : ℕ → Price} {p : Point} {z : Option ℕ} {rs : List (Request X)}
    (h : Revealed (fun r : Input X => some r.2) (embed b z) (rs.map (observe b)) p) :
    embed b (forget p) = p ∧ Revealed (fun r => some (bit r)) z rs (forget p) := by
  rcases h with rfl|⟨u,hu,eq⟩
  · simp [Revealed]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    have e : embed b (bit r) = p := Option.some.inj eq
    rw [←e,forget_embed]
    exact ⟨rfl,Or.inr ⟨r,hr,rfl⟩⟩

private theorem unslot {f : Request X → Option X} {b : ℕ → Price} {p z : X} {rs : List (Request X)}
    (h : Revealed (f ∘ Prod.fst) z (rs.map (observe b)) p) : Revealed f z rs p := by
  rcases h with h|⟨r,hr,e⟩
  · exact Or.inl h
  obtain ⟨r,hr0,rfl⟩ := List.mem_map.mp hr
  exact Or.inr ⟨r,hr0,e⟩

def Bound (dx dy : X → X → ℝ)
    (A : (ℕ → Price) → Config X → Strategy (Request X) (Config X)) :=
  ∀ b O, Valid serve Segment O (A b O) ∧
    (∀ rs, Segment rs →
      Revealed left O.1.1 rs (A b O rs).1.1 ∧ Revealed right O.1.2 rs (A b O rs).1.2 ∧
      Revealed (fun r => some (bit r)) O.2 rs (A b O rs).2) ∧
    ∀ rs cs, Segment rs → List.Forall₂ serve rs cs →
      cost (By.dist dx dy (distance b)) (A b O) rs ≤
        17203212800 * walk (By.dist dx dy (distance b)) O cs

/-- Theorem 5.4, with independent slot metrics and the exact reset grammar.
The same family of strategies works for every assignment of leaf prices. -/
theorem uniform (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) :
    ∃ A, Hidden A ∧ Bound dx dy A := by
  choose V valid known pay using
    By.revealed mx my metric_laws (left ∘ Prod.fst) (right ∘ Prod.fst) Prod.snd none
  let A := fun (b : ℕ → Price) (O : Config X) (rs : List (Request X)) =>
    decode (V (encode b O) (rs.map (observe b)))
  refine ⟨A,?_,?_⟩
  · intro b b' O rs start reqs
    have e : encode b O = encode b' O := Prod.ext rfl (same start)
    have f : rs.map (observe b) = rs.map (observe b') :=
      List.map_congr_left (fun r hr => Prod.ext rfl (same (reqs r hr)))
    simp only [A,e,f]
  intro b O
  let W := V (encode b O)
  have seen := fun {rs : List (Request X)} (h : Segment rs) =>
    known (encode b O) _ (observed b h)
  have image (rs) (h : Segment rs) : encode b (A b O rs) = W (rs.map (observe b)) :=
    Prod.ext rfl (unprice (seen h).2.2).1
  have price (rs) (h : Segment rs) :
      cost (By.dist dx dy (distance b)) (A b O) rs =
      cost (By.dist dx dy metric) W (rs.map (observe b)) := by
    induction rs using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs r ih =>
      have prev := prev_segment h
      rw [cost_snoc,List.map_append,List.map_singleton,cost_snoc,ih prev,← lift_cost,
        image rs prev,image _ h,List.map_append,List.map_singleton]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [A,List.map_nil,(valid (encode b O)).1]
    simp [decode,encode]
  · intro rs r h
    have live := observed b h
    rw [List.map_append,List.map_singleton] at live
    simp only [A,List.map_append,List.map_singleton]
    exact transfer b ((valid _).2 _ _ live)
  · intro rs h
    exact ⟨unslot (seen h).1,unslot (seen h).2.1,(unprice (seen h).2.2).2⟩
  · intro rs cs h legal
    have live := observed b h
    obtain ⟨D,opt⟩ := (By.regular mx my metric_laws (encode b O) _ live).1
    obtain ⟨_,path⟩ := lift_path dx dy b O legal
    rw [price rs h]
    exact (pay _ _ live D opt).trans (mul_le_mul_of_nonneg_left (opt.2 _ _ path) (by norm_num))

theorem theorem_5_4 {d : X → X → ℝ} (m : Phase.DistLaws d) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    ∃ A, Hidden A ∧ Bound (fun x y => u * d x y) (fun x y => v * d x y) A :=
  uniform (scaled_laws m hu.le) (scaled_laws m hv.le)

end Online.Star
