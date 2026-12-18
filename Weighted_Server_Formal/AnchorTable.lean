import AnchorStream

/-!
The generated star stream is the observation of an ordinary gap-star word.
We can assign positive prices to the gaps, including the unobserved ones,
afterwards. The online policy is fed only the observed stream.
-/
noncomputable section
namespace PairBridge.Anchor.Env
open Online.Star
open scoped Classical
variable {X : Type} (E : Env X)

theorem gap_count (rs : List X) :
    (E.run rs).gap = (rs.filter (fun x => decide (¬ E.A x))).length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [run_snoc,List.filter_append]
    by_cases a : E.A r
    · rw [E.stepA _ a]; simp [serveA,a,ih]
    · rw [E.stepB _ a]; simp [anchor,a,ih]

private theorem full_extend (rs : List X) : ∀ ts, Full (some (E.run rs).gap) ts →
    Full (some 0) (((E.run rs).stream.map Prod.fst) ++ ts) := by
  induction rs using List.reverseRecOn with
  | nil => intro ts h; exact h
  | append_singleton rs r ih =>
    intro ts h
    rw [E.run_snoc] at h ⊢
    by_cases a : E.A r
    · rw [E.stepA _ a] at h ⊢
      simp only [serveA,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,query]
      exact ih _ (.ask r (E.mask r) h)
    · rw [E.stepB _ a] at h ⊢
      simp only [anchor,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,reset]
      exact ih _ (.next h)

/-- Prepending the dummy reset at gap zero gives exactly the full input grammar. -/
theorem full (rs : List X) :
    Full none (.reset 0 :: ((E.run rs).stream.map Prod.fst)) :=
  .first (by simpa using E.full_extend rs [] (.done _))

theorem segment (rs : List X) : Segment ((E.run rs).stream.map Prod.fst) :=
  ⟨[.reset 0],[],by simpa using E.full rs⟩

private def Table (c : Context X) := ∃ b : ℕ → Price, ∀ u ∈ c.stream,
  u.2 = embed b (bit u.1) ∧ ∀ g, bit u.1 = some g →
  g ≤ c.gap ∧ (g = c.gap → (b g).val = c.fee)

private theorem table (rs : List X) : Table (E.run rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨fun _ => ⟨E.B,E.positive⟩,by simp [run,init]⟩
  | append_singleton rs r ih =>
    obtain ⟨b,hb⟩ := ih
    rw [E.run_snoc]
    by_cases a : E.A r
    · rw [E.stepA _ a]
      let c := E.run rs
      have pos := E.newPositive (E.good rs) a
      let t : Price := ⟨E.price c r,pos⟩
      let f : ℕ → Price := fun g => if g = c.gap then t else b g
      refine ⟨f,?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨old,history⟩ := hb u h
        refine ⟨old.trans ?_,?_⟩
        · cases e : bit u.1 with
          | none => rfl
          | some g =>
            have same : b g = f g := by
              unfold f
              split
              · rename_i eq
                have prev := (history g e).2 eq
                have pn : c.fee ≠ 0 := by rw [←show (b g).val = c.fee from prev]; exact (b g).property.ne'
                apply Subtype.ext
                exact prev.trans (if_neg pn).symm
              · rfl
            simp [embed,same]
        · intro g e
          refine ⟨(history g e).1,?_⟩
          change g = c.gap → (f g).val = E.price c r
          intro eq
          simp [f,eq,t]
      · obtain rfl := List.mem_singleton.mp h
        change mark c.gap (E.price c r) = embed f (some c.gap) ∧
          ∀ g, some c.gap = some g → g ≤ c.gap ∧ (g = c.gap → (f g).val = E.price c r)
        have hp : 0 < E.price c r := pos
        simp [mark,hp,embed,f,t]
    · rw [E.stepB _ a]
      refine ⟨b,?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨old,history⟩ := hb u h
        refine ⟨old,?_⟩
        intro g e
        have lt := Nat.lt_succ_of_le (history g e).1
        exact ⟨lt.le,fun eq => False.elim (lt.ne eq)⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,fun _ e => by cases e⟩

/-- The observed leaf contains the gap number and that gap's unique price.
In particular, equal prices in different gaps give different leaves. -/
theorem observation (rs : List X) : ∃ b : ℕ → Price,
    (E.run rs).stream = ((E.run rs).stream.map Prod.fst).map (observe b) := by
  obtain ⟨b,hb⟩ := E.table rs
  refine ⟨b,?_⟩
  rw [List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left (fun u hu => Prod.ext rfl (hb u hu).1))

end PairBridge.Anchor.Env
