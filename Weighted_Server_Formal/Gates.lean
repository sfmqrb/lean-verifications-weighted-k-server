import Work

/-!
A request has a finite gate family from x if there is a finite nonempty
list of ways to serve it such that every route from x to any service
point can pass through a member of the list at no extra cost. We allow
infinitely many service points. Products with finite coordinate requests
have this property, and the property passes to orbit metrics.
-/
namespace Phase
open Cost
variable {S C : Type} [Cost C] {d : S → S → C}

/-- Finite gate family for each departure state. -/
def Gated (d : S → S → C) (r : S → Prop) : Prop :=
  ∀ x, ∃ ys : List S, ys ≠ [] ∧ (∀ y ∈ ys, r y) ∧
    ∀ z, r z → ∃ y ∈ ys, d x y + d y z ≤ d x z

/-- A final service state, or unrestricted for an empty word. -/
def IsLastService (rs : List (S → Prop)) (s : S) : Prop :=
  ∀ r, rs.getLast? = some r → r s

/-- A finite list of realizable states and costs dominates all routes
with a terminal move. The states in this list serve the last request. -/
private def Menu (d : S → S → C) (O : S) (rs : List (S → Prop)) : Prop :=
  ∃ l : List (S × C), l ≠ [] ∧
    (∀ p ∈ l, Path d O rs p.1 p.2 ∧ IsLastService rs p.1) ∧
    ∀ z t, Path d O rs z t → ∃ p ∈ l, p.2 + d p.1 z ≤ t

private theorem nil_menu (m : DistLaws d) (O : S) : Menu d O [] := by
  refine ⟨[(O, 0)], by simp, ?_, ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨.idle O, fun _ h => by cases h⟩
  · intro z t h
    exact ⟨(O,0),by simp,by simpa only [zero_add] using h.direct m⟩

private theorem single_split (m : DistLaws d) {a b : S} {t : C} {r : S → Prop}
    {rs : List (S → Prop)} (h : Path d a rs b t) (e : rs = [r]) :
    ∃ y, r y ∧ d a y + d y b ≤ t := by
  induction h with
  | idle a => cases e
  | @move a x b _ _ _ ih =>
    obtain ⟨y,hy,le⟩ := ih e
    exact ⟨y,hy,Cost.trans (add_le (m.tri a x y) (refl _))
      (by rw [Cost.assoc]; exact add_le (refl _) le)⟩
  | @hit a _ _ _ _ hr tail _ =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact ⟨a,hr,by rw [m.zero,zero_add]; exact tail.direct m⟩

private theorem menu_snoc (m : DistLaws d) {O : S} {rs : List (S → Prop)}
    {r : S → Prop} (M : Menu d O rs) (g : Gated d r) : Menu d O (rs ++ [r]) := by
  obtain ⟨l,ne,valid,cheaper⟩ := M
  let gate := fun x => Classical.choose (g x)
  have hgate := fun x => Classical.choose_spec (g x)
  let next := fun (p : S × C) => (gate p.1).map (fun y => (y, p.2 + d p.1 y))
  refine ⟨l.flatMap next, ?_, ?_, ?_⟩
  · have hj : ∃ p, p ∈ l := by cases l with
      | nil => contradiction
      | cons p _ => exact ⟨p, by simp⟩
    obtain ⟨p,hp⟩ := hj
    obtain ⟨y,hy⟩ : ∃ y, y ∈ gate p.1 := by
      have hne : gate p.1 ≠ [] := (hgate p.1).1
      cases h : gate p.1 with
      | nil => contradiction
      | cons y _ => exact ⟨y, by simp⟩
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨p,hp,
      show (y,p.2+d p.1 y) ∈ next p from List.mem_map.mpr ⟨y,hy,rfl⟩⟩)
  · intro q hq
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have hr : r y := (hgate p.1).2.1 _ hy
    have step : Path d p.1 [r] y (d p.1 y + 0) := .move (.hit hr (.idle y))
    rw [Cost.comm _ (0:C),zero_add] at step
    refine ⟨(valid p hp).1.join step, ?_⟩
    intro r' er
    rw [List.getLast?_concat] at er
    cases er
    exact hr
  · intro z t h
    obtain ⟨x,u,v,a,b,e⟩ := h.split_aux rs [r] rfl
    obtain ⟨p,hp,pay⟩ := cheaper _ _ a
    obtain ⟨y,hy,ly⟩ := single_split m b rfl
    obtain ⟨w,hw,hg⟩ := (hgate p.1).2.2 _ hy
    refine ⟨(w, p.2+d p.1 w), List.mem_flatMap.mpr
      ⟨p,hp,List.mem_map.mpr ⟨w,hw,rfl⟩⟩, ?_⟩
    change p.2 + d p.1 w + d w z ≤ t
    calc
      _ ≤ p.2 + d p.1 w + (d w y + d y z) := add_le (refl _) (m.tri _ _ _)
      _ = p.2 + (d p.1 w + d w y) + d y z := by ac_rfl
      _ ≤ p.2 + (d p.1 x + d x y) + d y z :=
        add_le (add_le (refl _) (Cost.trans hg (m.tri _ _ _))) (refl _)
      _ = p.2 + d p.1 x + (d x y + d y z) := by ac_rfl
      _ ≤ u + v := add_le pay ly
      _ = t := e

private theorem menu_exists (m : DistLaws d) (O : S) (rs : List (S → Prop))
    (gs : ∀ r ∈ rs, Gated d r) : Menu d O rs := by
  have rev (t : List (S → Prop)) (h : ∀ r ∈ t, Gated d r) : Menu d O t.reverse := by
    induction t with
    | nil => exact nil_menu m O
    | cons r t ih =>
      rw [List.reverse_cons]
      exact menu_snoc m (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (h r (by simp))
  simpa only [List.reverse_reverse] using rev rs.reverse (fun r hr => gs r (List.mem_reverse.mp hr))

theorem gated_min_list {A : Type} (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (l : List A) (ne : l ≠ []) (cost : A → C) : ∃ p ∈ l, ∀ q ∈ l, cost p ≤ cost q := by
  let v := fun i => if h : i < l.length then cost l[i] else (0:C)
  obtain ⟨k,hk,least⟩ := pick_min total v (List.length_pos_iff.mpr ne)
  refine ⟨l[k],List.getElem_mem hk, ?_⟩
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
  simpa only [v,dif_pos hk,dif_pos hj] using least j hj

theorem gated_opt (m : DistLaws d) (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (O : S) (rs : List (S → Prop)) (gs : ∀ r ∈ rs, Gated d r) :
    ∃ P, Opt d O rs P := by
  obtain ⟨l,ne,valid,cheaper⟩ := menu_exists m O rs gs
  obtain ⟨p,hp,minimum⟩ := gated_min_list total l ne Prod.snd
  refine ⟨p.2, ⟨p.1,(valid p hp).1⟩, ?_⟩
  intro z t h
  obtain ⟨q,hq,pay⟩ := cheaper z t h
  exact Cost.trans (minimum _ hq) (Cost.trans (le_of_add_nn _ (m.nn _ _)) pay)

theorem gated_work (m : DistLaws d) (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (anti : ∀ s t : C, s ≤ t → t ≤ s → s = t)
    (O : S) (rs : List (S → Prop)) (gs : ∀ r ∈ rs, Gated d r) :
    ∃ f s n, Work d O rs f ∧ Supports f d s n ∧
      ∀ i, i < n → IsLastService rs (s i) := by
  obtain ⟨l,ne,valid,cheaper⟩ := menu_exists m O rs gs
  let pick := fun z => gated_min_list total l ne (fun p => p.2 + d p.1 z)
  let a := fun z => Classical.choose (pick z)
  have sel := fun z => Classical.choose_spec (pick z)
  let f := fun z => (a z).2 + d (a z).1 z
  have w : Work d O rs f := by
    intro z
    have step : Path d (a z).1 [] z (d (a z).1 z + 0) := .move (.idle _)
    rw [Cost.comm _ (0:C),zero_add] at step
    have h := (valid (a z) (sel z).1).1.join step
    rw [List.append_nil] at h
    refine ⟨h, ?_⟩
    intro t ht
    obtain ⟨p,hp,pay⟩ := cheaper z t ht
    exact Cost.trans ((sel z).2 _ hp) pay
  let s := fun i => if h : i < l.length then l[i].1 else O
  refine ⟨f,s,l.length,w,?_,?_⟩
  · intro z
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ((sel z).1 : a z ∈ l)
    have es : s i = (a z).1 := by simp only [s,dif_pos hi,eq,a]
    have step : Path d (s i) [] z (d (s i) z + 0) := .move (.idle _)
    rw [Cost.comm _ (0:C),zero_add] at step
    have h := (w (s i)).1.join step
    rw [List.append_nil] at h
    refine ⟨i,hi,anti _ _ ((w z).2 _ h) ?_⟩
    rw [es]
    exact add_le ((w _).2 _ (valid (a z) (sel z).1).1) (refl _)
  · intro i hi
    simp only [s,dif_pos hi]
    exact (valid _ (List.getElem_mem hi)).2

theorem Path.reversed (m : DistLaws d) {x y : S} {rs : List (S → Prop)} {t : C}
    (p : Path d x rs y t) : Path d y rs.reverse x t := by
  induction p with
  | idle x => exact .idle _
  | @move x z y rs t _ ih =>
    have step : Path d z [] x (d z x + 0) := .move (.idle x)
    have h := ih.join step
    rw [List.append_nil, Cost.comm (d z x) 0, zero_add, m.sym z x, Cost.comm t] at h
    exact h
  | @hit x y rs r t hr _ ih =>
    have h := ih.join (Path.hit hr (.idle x))
    rw [Cost.comm t 0, zero_add] at h
    rw [List.reverse_cons]
    exact h

theorem gated_free (m : DistLaws d) (total : ∀ s t : C, s ≤ t ∨ t ≤ s)
    (rs : List (S → Prop)) (gs : ∀ r ∈ rs, Gated d r) : ∃ w, FreeWork d rs w := by
  let opt := fun z => gated_opt m total z rs.reverse (fun r hr => gs r (List.mem_reverse.mp hr))
  refine ⟨fun z => Classical.choose (opt z), ?_⟩
  intro z
  obtain ⟨⟨x,p⟩,best⟩ := Classical.choose_spec (opt z)
  have back := p.reversed m
  rw [List.reverse_reverse] at back
  exact ⟨⟨x,back⟩,fun _ _ h => best _ _ (h.reversed m)⟩

end Phase

namespace Phase
open Cost
variable {S C : Type} [Cost C] {d : S → S → C}

theorem Gated.quotient {Q : Type} {δ : Q → Q → C} (project : S → Q)
    (onto : ∀ a, ∃ x, project x = a)
    (short : ∀ x y, δ (project x) (project y) ≤ d x y)
    (lift : ∀ x b, ∃ y, project y = b ∧ d x y = δ (project x) b)
    {r : Q → Prop} (g : Gated d (fun x => r (project x))) : Gated δ r := by
  intro a
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨l,ne,valid,gate⟩ := g x
  refine ⟨l.map project,by simp [ne],?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact valid y hy
  · intro b hb
    obtain ⟨z,hz,ez⟩ := lift x b
    subst b
    obtain ⟨y,hy,pay⟩ := gate z hb
    exact ⟨project y, List.mem_map.mpr ⟨y,hy,rfl⟩,
      Cost.trans (add_le (short _ _) (short _ _)) (by rw [← ez]; exact pay)⟩

theorem Gated.transfer {r q : S → Prop} (g : Gated d r) (e : ∀ x, r x ↔ q x) : Gated d q := by
  have eq : r = q := funext fun x => propext (e x)
  exact eq ▸ g

theorem Gated.or {r q : S → Prop} (gr : Gated d r) (gq : Gated d q) :
    Gated d (fun x => r x ∨ q x) := by
  intro x
  obtain ⟨a,na,va,ga⟩ := gr x
  obtain ⟨b,_,vb,gb⟩ := gq x
  refine ⟨a ++ b, by simp [na], ?_, ?_⟩
  · intro y hy
    exact (List.mem_append.mp hy).imp (va y) (vb y)
  · intro z hz
    rcases hz with hr|hq
    · obtain ⟨y,hy,p⟩ := ga z hr
      exact ⟨y, List.mem_append.mpr (.inl hy), p⟩
    · obtain ⟨y,hy,p⟩ := gb z hq
      exact ⟨y, List.mem_append.mpr (.inr hy), p⟩

theorem Gated.single (m : DistLaws d) (p : S) : Gated d (fun z => z = p) := by
  intro x
  refine ⟨[p],by simp, fun _ h => List.mem_singleton.mp h,?_⟩
  intro y e
  change y = p at e
  subst y
  exact ⟨p,by simp,by rw [m.zero,Cost.comm _ (0:C), zero_add];exact refl _⟩

variable {T : Type} {e : T → T → C}

theorem Gated.left {r : S → Prop} (g : Gated d r) (m : DistLaws e) :
    Gated (fun x y : S × T => d x.1 y.1 + e x.2 y.2) (fun x => r x.1) := by
  intro x
  obtain ⟨l,ne,v,a⟩ := g x.1
  refine ⟨l.map (fun y => (y,x.2)),by simp [ne],?_,?_⟩
  · intro y h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact v z hz
  · intro y h
    obtain ⟨z,hz,le⟩ := a y.1 h
    refine ⟨(z,x.2),List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    change d x.1 z + e x.2 x.2 + (d z y.1 + e x.2 y.2) ≤ d x.1 y.1 + e x.2 y.2
    rw [m.zero,Cost.comm _ (0:C),zero_add,← Cost.assoc]
    exact add_le le (refl _)

theorem Gated.right {r : T → Prop} (g : Gated e r) (m : DistLaws d) :
    Gated (fun x y : S × T => d x.1 y.1 + e x.2 y.2) (fun x => r x.2) := by
  intro x
  obtain ⟨l,ne,v,a⟩ := g x.2
  refine ⟨l.map (fun y => (x.1,y)),by simp [ne],?_,?_⟩
  · intro y h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact v z hz
  · intro y h
    obtain ⟨z,hz,le⟩ := a y.2 h
    refine ⟨(x.1,z),List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    change d x.1 x.1 + e x.2 z + (d x.1 y.1 + e z y.2) ≤ d x.1 y.1 + e x.2 y.2
    rw [m.zero,zero_add,← Cost.assoc,Cost.comm (e x.2 z),Cost.assoc]
    exact add_le (refl _) le

end Phase
