import Model

/-! A countable star embeds into one fixed star with intrinsically priced leaves. -/
noncomputable section
namespace Online.Star

abbrev Price := {r : ℝ // 0 < r}

def radius (b : ℕ → Price) : Option ℕ → ℝ
  | none => 0
  | some i => (b i).val

def distance (b : ℕ → Price) (x y : Option ℕ) : ℝ :=
  if x = y then 0 else radius b x + radius b y

theorem laws (b : ℕ → Price) : Phase.DistLaws (distance b) := by
  have pos (x : Option ℕ) : 0 ≤ radius b x := by
    cases x with
    | none => exact le_rfl
    | some i => exact (b i).property.le
  exact ⟨fun x y => by unfold distance; split; exact le_rfl; exact add_nonneg (pos _) (pos _),
    fun x => by simp [distance],fun x y => by simp [distance,eq_comm,add_comm],
    fun x y z => by
      by_cases h : x = y
      · subst y; simp [distance]
      by_cases g : y = z
      · subst z; simp [distance]
      simp only [distance,if_neg h,if_neg g]
      split <;> linarith only [pos x,pos y,pos z]⟩

abbrev Point := Option (ℕ × Price)

def size : Point → ℝ
  | none => 0
  | some p => p.2.val

open scoped Classical in
def metric (x y : Point) : ℝ := if x = y then 0 else size x + size y

theorem metric_laws : Phase.DistLaws metric := by
  have pos (x : Point) : 0 ≤ size x := by
    cases x with
    | none => exact le_rfl
    | some p => exact p.2.property.le
  exact ⟨fun x y => by unfold metric; split; exact le_rfl; exact add_nonneg (pos _) (pos _),
    fun x => by simp [metric],fun x y => by simp [metric,eq_comm,add_comm],
    fun x y z => by
      by_cases h : x = y
      · subst y; simp [metric]
      by_cases g : y = z
      · subst z; simp [metric]
      simp only [metric,if_neg h,if_neg g]
      split <;> linarith only [pos x,pos y,pos z]⟩

def embed (b : ℕ → Price) (x : Option ℕ) : Point := x.map (fun i => (i,b i))

def forget (x : Point) : Option ℕ := x.map Prod.fst

@[simp] theorem forget_embed (b : ℕ → Price) (x : Option ℕ) : forget (embed b x) = x := by
  cases x <;> rfl

theorem isometry (b : ℕ → Price) (x y : Option ℕ) :
    metric (embed b x) (embed b y) = distance b x y := by
  have eq : embed b x = embed b y ↔ x = y :=
    ⟨fun h => by simpa only [forget_embed] using congrArg forget h,congrArg _⟩
  have sz (a) : size (embed b a) = radius b a := by cases a <;> rfl
  simp [metric,distance,eq,sz]

end Online.Star
