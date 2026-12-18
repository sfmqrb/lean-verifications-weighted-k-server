import Shared
import Game
import RealWalker

/-!
The exact light-heavy reach estimate in Lemma 6.3. The cost of approaching
the two initial positions charges each benchmark coordinate only once.
-/
noncomputable section
namespace PairBridge.Shared
open ServerCover Online Candidates
open scoped Classical

variable {X : Type}

private theorem axis_sub {S : Type} {rs : List X} {cs : List S} {hit : X → S → Prop}
    (covers : List.Forall₂ hit rs cs)
    (which : S → X) (keep : X → Bool)
    (forced : ∀ r p, p ∈ cs → hit r p → keep r → which p = r) :
    (rs.filter keep).Sublist (cs.map which) := by
  induction covers with
  | nil => exact List.Sublist.refl _
  | @cons r p rs cs h _ ih =>
    have s := ih (fun t z hz => forced t z (List.mem_cons_of_mem _ hz))
    rw [List.filter_cons,List.map_cons]
    split
    · next k => rw [forced r p List.mem_cons_self h k]; exact s.cons₂ _
    · exact s.cons _

private theorem visit {d : X → X → ℝ} (metric : Phase.DistLaws d)
    (x y : X) (l : List X) (mem : y ∈ l) : d x y ≤ length d (x::l) := by
  rw [length_walk]
  induction l generalizing x with
  | nil => cases mem
  | cons z zs ih =>
    rw [walk]
    rcases List.mem_cons.mp mem with h|h
    · subst z
      exact le_add_of_nonneg_right (walk_nonneg metric _ _)
    · exact (metric.tri _ z _).trans (add_le_add_left (ih z h) _)

variable (D : Transfer.Dist X ℝ) (v u : ℝ) (E : X → Label → Prop) (O : State X) (B : ℝ)

theorem choice_exact (hv : 1 ≤ v) (hu : v ≤ u) (j : Label)
    (radius : ∀ r, Anchor.active D v u E O B r → E r j →
       price 1 v u j * D.d (O j) r ≤ 3 * B)
    {x y : PairBridge.Pair X} {rs : List X} {β : ℝ}
    (p : Phase.Path (pairDist D 1 v u .L j) x (rs.map (hit2S E .L j)) y β) :
    length D.d (rs.filter (near D O B)) ≤ β ∨
    length D.d (rs.filter (marked D v u E O B)) ≤ β ∨
    ∃ t, Phase.Path (pairDist D 1 v u .L j) (tuple (O .L) (O j))
        (rs.map (hit2S E .L j)) y t ∧ t ≤ 4*B+2*β := by
  let c := price 1 v u j
  have w : 1 ≤ c := price_min 1 v u hv hu _
  have nn := zero_le_one.trans w
  have m := pair_laws D 1 v u zero_le_one hv hu .L j
  obtain ⟨cs,serv,pay⟩ := Online.path_route m p
  let low := cs.map (fun t => t false)
  let high := cs.map (fun t => t true)
  have lengths : length D.d (x false :: low) + c * length D.d (x true :: high) ≤ β := by
    rw [←length_walk] at pay
    change length (two D 1 c) (x :: cs) ≤ β at pay
    rw [RealWalker.pair_length] at pay
    exact pay
  have lo : length D.d low + c * length D.d high ≤ β :=
    (RealWalker.pair_length D c cs) ▸ ((length_drop m x cs).trans pay)
  by_cases a : ∃ r ∈ cs, D.d (O .L) (r false) ≤ B
  · by_cases b : ∃ r ∈ cs, c * D.d (O j) (r true) ≤ 3 * B
    · right;right
      obtain ⟨r,hr,ar⟩ := a
      obtain ⟨s,hs,bs⟩ := b
      have al := visit (dLaws D) (x false) (r false) low (List.mem_map.mpr ⟨r,hr,rfl⟩)
      have bh := visit (dLaws D) (x true) (s true) high (List.mem_map.mpr ⟨s,hs,rfl⟩)
      rw [D.sym] at al bh
      have ml := D.tri (O .L) (r false) (x false)
      have mh := mul_le_mul_of_nonneg_left (D.tri (O j) (s true) (x true)) nn
      refine ⟨_,.move p,?_⟩
      change 1 * D.d (O .L) (x false) + c * D.d (O j) (x true) + β ≤ _
      linarith only [al,ml,mh,mul_le_mul_of_nonneg_left bh nn,ar,bs,lengths]
    right; left
    have sub : (rs.filter (marked D v u E O B)).Sublist low := by
      apply axis_sub serv
      intro r t ht hit keep
      rcases hit with e|⟨eq,h⟩
      · exact e.1
      · exfalso
        apply b
        exact ⟨t,ht,by rw [eq];exact radius r (of_decide_eq_true keep) h⟩
    have hn : 0 ≤ length D.d high := by
      cases high with
      | nil => exact le_rfl
      | cons z zs => rw [length_walk]; exact walk_nonneg (dLaws D) z zs
    exact (RealWalker.length_sub (dLaws D) sub).trans
      ((le_add_of_nonneg_right (mul_nonneg nn hn)).trans lo)
  left
  have sub : (rs.filter (near D O B)).Sublist high := by
    apply axis_sub serv
    intro r t ht hit keep
    rcases hit with ⟨eq,_⟩|e
    · exfalso
      apply a
      exact ⟨t,ht,by rw [eq];exact of_decide_eq_true keep⟩
    · exact e.1
  have nonneg (l : List X) : 0 ≤ length D.d l := by
    cases l with
    | nil => exact le_rfl
    | cons z zs => rw [length_walk]; exact walk_nonneg (dLaws D) z zs
  exact (RealWalker.length_sub (dLaws D) sub).trans
    ((le_mul_of_one_le_left (nonneg _) w).trans ((le_add_of_nonneg_left (nonneg low)).trans lo))

end PairBridge.Shared
