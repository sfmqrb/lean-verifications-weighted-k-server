import Product
import Journey
import Mathlib.Data.List.Chain

/-!
The bypass problem admits arbitrary bit spaces. The adjacent-request
condition only requires a constant named leaf between two resets. In
particular a star with leaves (gap number, positive length) is one fixed
space, independent of all names that will be requested in the future.
-/
noncomputable section
namespace Online.By
variable {X Y Z R : Type} {dx : X → X → ℝ} {dy : Y → Y → ℝ} {db : Z → Z → ℝ}
variable {rx : R → Option X} {ry : R → Option Y} {rb : R → Z} {z : Z}

abbrev State (X Y Z : Type) := (X × Y) × Z

def dist (dx : X → X → ℝ) (dy : Y → Y → ℝ) (db : Z → Z → ℝ) (u v : State X Y Z) :=
  (dx u.1.1 v.1.1 + dy u.1.2 v.1.2) + db u.2 v.2

def hit (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (r : R) (u : State X Y Z) :=
  (rx r = some u.1.1 ∨ ry r = some u.1.2) ∨ rb r = u.2

def Legal (rx : R → Option X) (ry : R → Option Y) (rb : R → Z) (z : Z) (rs : List R) :=
  (∀ r ∈ rs, (rx r = none ∧ ry r = none) ↔ rb r = z) ∧
    rs.Chain' (fun s t => rb s = z ∨ rb t = z ∨ rb s = rb t)

theorem closed : Closed (Legal rx ry rb z) :=
  ⟨⟨by simp, List.chain'_nil⟩,fun _ _ h =>
    ⟨⟨fun r hr => h.1 _ (List.mem_append_left _ hr),h.2.left_of_append⟩,
      ⟨fun r hr => h.1 _ (List.mem_append_right _ hr),h.2.right_of_append⟩⟩⟩

theorem metric (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db) :
    Phase.DistLaws (dist dx dy db) where
  nn x y := add_nonneg (add_nonneg (mx.nn _ _) (my.nn _ _)) (mb.nn _ _)
  zero x := by simp [dist,mx.zero,my.zero,mb.zero]
  sym x y := by unfold dist; rw [mx.sym,my.sym,mb.sym]
  tri x y z := by
    unfold dist
    linarith only [mx.tri x.1.1 y.1.1 z.1.1, my.tri x.1.2 y.1.2 z.1.2, mb.tri x.2 y.2 z.2]

theorem regular (mx : Phase.DistLaws dx) (my : Phase.DistLaws dy) (mb : Phase.DistLaws db) :
    Regular (dist dx dy db) (hit rx ry rb) (Legal rx ry rb z) := by
  apply regular_of_gated (metric mx my mb)
  intro rs _ r _ x
  let namedX := (rx r).toList.map (fun a => ((a,x.1.2),x.2))
  let namedY := (ry r).toList.map (fun b => ((x.1.1,b),x.2))
  refine ⟨(x.1,rb r) :: (namedX ++ namedY),by simp,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with eq|other
    · exact Or.inr (by rw [eq])
    rcases List.mem_append.mp other with hx|hy
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact Or.inl (Or.inl (by simpa using ha))
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact Or.inl (Or.inr (by simpa using hb))
  · rintro y ((hx|hy)|hb)
    · refine ⟨((y.1.1,x.1.2),x.2),by simp [namedX,hx],?_⟩
      simp only [dist,mx.zero,my.zero,mb.zero,add_zero,zero_add]
      linarith
    · refine ⟨((x.1.1,y.1.2),x.2),by simp [namedY,hy],?_⟩
      simp only [dist,mx.zero,my.zero,mb.zero,add_zero,zero_add]
      linarith
    · exact ⟨(x.1,rb r),by simp,by simp [dist,hb,mx.zero,my.zero,mb.zero,add_comm]⟩

end Online.By
