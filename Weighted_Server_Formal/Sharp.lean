/-
Four-point sharpness example for WeightedSplice.weightedSplicing.
The rows, distance sums and service predicate are the ones in Weighted.
-/
import Weighted

namespace Sharp

open WeightedSplice
noncomputable section
set_option maxHeartbeats 1800000

abbrev Point := Bool × Bool
abbrev F0 := Frame Nat Point
abbrev R0 := Row Nat Point
def pos (N : Nat) (x : Point) : Nat := (if x.1 then N else 0) + (if x.2 then 1 else 0)

def line (N : Nat) : Metric Point where
  d x y := (pos N x - pos N y) + (pos N y - pos N x)
  refl := by intro x; omega
  sym := by intro x y; omega
  tri := by intro x y z; omega

variable (N : Nat)

theorem apart (hn : 2 ≤ N) (x y : Point) (e : (line N).d x y = 0) : x=y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [line,pos] at * <;> omega

theorem diam (x y : Point) : (line N).d x y ≤ N+1 := by
  simp only [line,pos]
  split <;> split <;> split <;> try split
  all_goals omega

theorem cross (x y : Point) (e : x.1 ≠ y.1) : N-1 ≤ (line N).d x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [line,pos] at * <;> omega

def walkers : List Nat := [0,1,2,3,4,5,6,7]
def atH (s : Bool) (i : Nat) : Point :=
  if i < 4 then (false,!s && decide (2 ≤ i)) else (true,s && decide (6 ≤ i))
def endpoint (s t q : Bool) : Point := (q,if q = s then t else false)
def atL (s t : Bool) (i : Nat) : Point :=
  if atH s i = endpoint s t false then endpoint s t true else
  if atH s i = endpoint s t true then endpoint s t false else
  endpoint s t (decide (i%2 = 1))
def frame (s t q : Bool) : F0 := ⟨endpoint s t q, atL s t, atH s⟩

-- s chooses which side alternates between blocks. t chooses a block's endpoints.
def block (s t : Bool) : Nat → List F0
  | 0 => []
  | m+1 => frame s t false :: frame s t true :: block s t m

def phase (m : Nat) (s : Bool) (t : Bool) (k : Nat) : List F0 :=
  match k with
  | 0 => []
  | j+1 => block s t m ++ phase m s (!t) j

def exampleInput (m k : Nat) := phase m false false k ++ phase m true false k

theorem oneMiss (s t q : Bool) :
    let f := frame s t q
    count walkers (fun i => f.l i = f.x ∨ f.h i = f.x) = 7 := by
  cases s <;> cases t <;> cases q <;>
    simp [frame,walkers,atL,atH,endpoint,count,List.countP_cons]

theorem inBlock {s t : Bool} {m : Nat} {f : F0} (h : f ∈ block s t m) :
    ∃ q, f=frame s t q := by
  induction m with
  | zero => simp [block] at h
  | succ m ih =>
    simp only [block,List.mem_cons] at h
    rcases h with e|e|hm
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
    exact ih hm

theorem inPhase {s t : Bool} {m k : Nat} {f : F0} (h : f ∈ phase m s t k) :
    ∃ b q, f=frame s b q := by
  induction k generalizing t with
  | zero => simp [phase] at h
  | succ j ih =>
    rcases List.mem_append.mp h with h|h
    · exact ⟨t,inBlock h⟩
    exact ih h

theorem population (m k : Nat) :
    ∀ f ∈ exampleInput m k, good walkers 1 f := by
  intro f hf
  rcases List.mem_append.mp hf with h|h <;> obtain ⟨b,q,e⟩ := inPhase h <;>
    subst f <;> unfold good <;> rw [oneMiss] <;> decide

theorem appendPay {T : Type} {xs ys : List T} {K : Nat} (c : T → T → Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, c a b ≤ K) :
    path c (xs ++ ys) ≤ path c xs + K + path c ys := by
  induction xs with
  | nil => simp [path]
  | cons a t ih =>
    specialize ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    cases t with
    | nil =>
      cases ys with
      | nil => simp [path]
      | cons b l =>
        have f := h a (by simp) b (by simp)
        change c a b + path c (b::l) ≤ 0 + K + path c (b::l)
        omega
    | cons b l =>
      change c a b + path c ((b::l) ++ ys) ≤ c a b + path c (b::l) + K + path c ys
      omega

theorem zeroPath {T : Type} (xs : List T) (c : T → T → Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, c a b = 0) : path c xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    specialize ih (fun b hb k hk => h b (List.mem_cons_of_mem _ hb) k (List.mem_cons_of_mem _ hk))
    cases t with
    | nil => rfl
    | cons b l => exact Nat.add_eq_zero_iff.mpr ⟨h a (by simp) b (by simp),ih⟩

theorem phaseHeavy (m k : Nat) (s t : Bool) :
    path (H (line N) walkers) (phase m s t k) = 0 := by
  apply zeroPath
  intro f hf z hz
  obtain ⟨a,b,e⟩ := inPhase hf
  obtain ⟨c,d,u⟩ := inPhase hz
  subst f; subst z
  simp [H,dist,total,frame,walkers,(line N).refl]

theorem blockLight (m : Nat) (s t : Bool) :
    path (L (line N) walkers) (block s t m) = 0 := by
  apply zeroPath
  intro f hf z hz
  obtain ⟨b,e⟩ := inBlock hf
  obtain ⟨d,u⟩ := inBlock hz
  subst f; subst z
  simp [L,dist,total,frame,walkers,(line N).refl]

theorem lightStep (f z : F0) : L (line N) walkers f z ≤ 8*(N+1) := by
  have h := fun i => diam N (f.l i) (z.l i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp [L,dist,total,walkers]
  omega

theorem inputHeavy (m k : Nat) :
    path (H (line N) walkers) (exampleInput m k) ≤ 4 := by
  unfold exampleInput
  have h : ∀ f ∈ phase m false false k, ∀ z ∈ phase m true false k, H (line N) walkers f z ≤ 4 := by
    intro f hf z hz
    obtain ⟨a,b,e⟩ := inPhase hf
    obtain ⟨c,d,u⟩ := inPhase hz
    subst f; subst z
    simp [H,dist,total,frame,walkers,atH,line,pos]
    omega
  have w := appendPay _ h
  rw [phaseHeavy,phaseHeavy] at w
  exact Nat.le_trans w (by decide)

theorem phaseLight (m k : Nat) (s t : Bool) :
    path (L (line N) walkers) (phase m s t k) ≤ (k-1)*(8*(N+1)) := by
  induction k generalizing t with
  | zero => simp [phase,path]
  | succ j ih =>
    cases j with
    | zero => simp [phase,blockLight]
    | succ a =>
      unfold phase
      apply Nat.le_trans (appendPay _ (fun f _ z _ => lightStep N f z))
      rw [blockLight]
      specialize ih (!t)
      simp only [Nat.succ_sub_one] at ih ⊢
      rw [Nat.succ_mul a (8*(N+1))]
      omega

theorem inputLight (m k : Nat) (h : 1 ≤ k) :
    path (L (line N) walkers) (exampleInput m k) ≤ (2*k-1)*(8*(N+1)) := by
  unfold exampleInput
  apply Nat.le_trans (appendPay _ (fun f _ z _ => lightStep N f z))
  have x := phaseLight N m k false false
  have y := phaseLight N m k true false
  have e : 2*k-1 = (k-1)+(k-1)+1 := by omega
  rw [e,Nat.add_mul,Nat.add_mul]
  omega

theorem frontMono (x : Point) {l r : List Point} (h : l.Sublist r) :
    path (line N).d (x::l) ≤ path (line N).d (x::r) := by
  induction h generalizing x with
  | slnil => exact Nat.le_refl _
  | @cons l r y p ih =>
    have step : path (line N).d (x::r) ≤
        (line N).d x y + path (line N).d (y::r) := by
      cases r with
      | nil => exact Nat.zero_le _
      | cons z rs =>
        change (line N).d x z + path (line N).d (z::rs) ≤
          (line N).d x y + ((line N).d y z + path (line N).d (z::rs))
        have e := (line N).tri x y z
        omega
    exact Nat.le_trans (ih x) step
  | cons₂ y p ih => exact Nat.add_le_add_left (ih y) _

theorem shortcut {l r : List Point} (h : l.Sublist r) :
    path (line N).d l ≤ path (line N).d r := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons l r y p ih =>
    cases r with
    | nil => exact ih
    | cons z rs => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons₂ y p _ => exact frontMono N y p

theorem headCost (x y : Point) {t : List Point} (h : y ∈ t) :
    (line N).d x y ≤ path (line N).d (x::t) := by
  have w := frontMono N x (List.singleton_sublist.mpr h)
  exact Nat.le_trans (Nat.le_add_right _ 0) w

theorem bothCost (x y : Point) {t : List Point} (a : x ∈ t) (b : y ∈ t) :
    (line N).d x y ≤ path (line N).d t := by
  induction t with
  | nil => simp at a
  | cons z t ih =>
    rcases List.mem_cons.mp a with ax | hx
    · subst x
      rcases List.mem_cons.mp b with e | by'
      · subst y;rw [(line N).refl];omega
      exact headCost N z y by'
    rcases List.mem_cons.mp b with e|hy
    · subst y;rw [(line N).sym];exact headCost N z x hx
    exact Nat.le_trans (ih hx hy) (shortcut N ((List.Sublist.refl t).cons z))

def proj (r : R0) := r.1.1
def hv (r : R0) := r.1.2
def lt (r : R0) := r.2
def tracks (rs : List R0) (fs : List F0) := rs.map proj = fs ∧ ∀ r ∈ rs, served r

theorem splitRun {rs : List R0} {a b : List F0} (tr : tracks rs (a++b)) :
    ∃ x y, rs=x++y ∧ tracks x a ∧ tracks y b := by
  obtain ⟨x,y,e,xa,yb⟩ := List.map_eq_append_iff.mp tr.1
  refine ⟨x,y,e,⟨xa,?_⟩,⟨yb,?_⟩⟩
  · intro r hr
    exact tr.2 r (by rw [e]; simp [hr])
  intro r hr
  exact tr.2 r (by rw [e]; simp [hr])

/-- A light server serving every request of one block travels at least
the distance between the two clusters on each of the 2m−1 links. -/
theorem shuttle_all_links (s t : Bool) (m : Nat) :
    (2*m-1)*(N-1) ≤ path (line N).d ((block s t m).map Frame.x) := by
  have sep := cross N (endpoint s t false) (endpoint s t true) (by simp [endpoint])
  induction m with
  | zero => simp [block]
  | succ m ih =>
    cases m with
    | zero =>
      change 1*(N-1) ≤ (line N).d (endpoint s t false) (endpoint s t true) + 0
      omega
    | succ k =>
      have eq : 2*(k+2)-1 = 2*(k+1)-1 + 2 := by omega
      rw [eq,Nat.add_mul]
      change _ ≤ (line N).d (endpoint s t false) (endpoint s t true) +
        ((line N).d (endpoint s t true) (endpoint s t false) +
        path (line N).d ((block s t (k+1)).map Frame.x))
      rw [(line N).sym (endpoint s t true)]
      omega

theorem shuttle (s t : Bool) (m : Nat) :
    m*(N-1) ≤ path (line N).d ((block s t m).map Frame.x) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (show m ≤ 2*m-1 by omega)) (shuttle_all_links N s t m)

theorem blockChoice_all_links {s t : Bool} {m : Nat} {rs : List R0}
    (tr : tracks rs (block s t m)) (conf : ∀ r ∈ rs, (hv r).1=s) :
    (2*m-1)*(N-1) ≤ path (line N).d (rs.map lt) ∨ (s,t) ∈ rs.map hv := by
  by_cases visit : (s,t) ∈ rs.map hv
  · exact Or.inr visit
  left
  have e : rs.map lt = (block s t m).map Frame.x := by
    rw [← tr.1, List.map_map]
    apply List.map_congr_left
    intro r hr
    have h : proj r ∈ block s t m := by rw [← tr.1]; exact List.mem_map_of_mem hr
    obtain ⟨q,e⟩ := inBlock h
    rcases tr.2 r hr with a|a
    · exact a
    have hp : hv r = (proj r).x := a
    rw [e] at hp
    have side := conf r hr
    rw [hp] at side
    change q=s at side
    subst q
    have mem := List.mem_map_of_mem (f:=hv) hr
    rw [hp] at mem
    simp only [frame,endpoint,if_true] at mem
    exact False.elim (visit mem)
  rw [e]; exact shuttle_all_links N s t m

theorem blockChoice {s t : Bool} {m : Nat} {rs : List R0} (tr : tracks rs (block s t m))
    (conf : ∀ r ∈ rs, (hv r).1=s) :
    m*(N-1) ≤ path (line N).d (rs.map lt) ∨ (s,t) ∈ rs.map hv :=
  Or.imp_left (Nat.le_trans (Nat.mul_le_mul_right _ (show m ≤ 2*m-1 by omega)))
    (blockChoice_all_links N tr conf)

def targets (s t : Bool) (k : Nat) : List Point :=
  match k with
  | 0 => []
  | j+1 => (s,t)::targets s (!t) j

theorem targetCost (s t : Bool) (k : Nat) :
    k-1 ≤ path (line N).d (targets s t k) := by
  induction k generalizing t with
  | zero => simp [targets]
  | succ k ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ a =>
      have e : (line N).d (s,t) (s,!t) = 1 := by cases s <;> cases t <;> simp [line,pos] <;> omega
      change a+2-1 ≤ (line N).d (s,t) (s,!t) + path (line N).d (targets s (!t) (a+1))
      rw [e]
      specialize ih (!t)
      omega

theorem phaseChoice {s t : Bool} {m k : Nat} {rs : List R0} (tr : tracks rs (phase m s t k))
    (conf : ∀ r ∈ rs, (hv r).1=s) :
    m*(N-1) ≤ path (line N).d (rs.map lt) ∨ (targets s t k).Sublist (rs.map hv) := by
  induction k generalizing t rs with
  | zero => exact Or.inr (List.nil_sublist _)
  | succ k ih =>
    obtain ⟨x,y,e,tx,ty⟩ := splitRun tr
    subst rs
    rw [List.map_append,List.map_append]
    rcases blockChoice N tx (fun i hi => conf i (by simp [hi])) with a | b
    · exact Or.inl (Nat.le_trans a (shortcut N (List.sublist_append_left _ _)))
    rcases ih ty (fun i hi => conf i (by simp [hi])) with c | d
    · exact Or.inl (Nat.le_trans c (shortcut N (List.sublist_append_right _ _)))
    exact Or.inr ((List.singleton_sublist.mpr b).append d)

theorem phaseLower {s t : Bool} {m : Nat} {rs : List R0}
    (tr : tracks rs (phase m s t N)) (conf : ∀ r ∈ rs, (hv r).1=s) :
    m*(N-1) ≤ path (line N).d (rs.map lt) + m*path (line N).d (rs.map hv) := by
  rcases phaseChoice N tr conf with l|h
  · omega
  have le := Nat.mul_le_mul_left m (Nat.le_trans (targetCost N s t N) (shortcut N h))
  omega

theorem lower {m : Nat} {rs : List R0} (tr : tracks rs (exampleInput m N)) :
    m*(N-1) ≤ lightLen (line N) rs + m*heavyLen (line N) (rs.map Prod.fst) := by
  have light : lightLen (line N) rs = path (line N).d (rs.map lt) :=
    (path_map (line N).d rs lt).symm
  have heavy : heavyLen (line N) (rs.map Prod.fst) = path (line N).d (rs.map hv) := by
    unfold heavyLen
    rw [path_map, path_map]
    rfl
  rw [light,heavy]
  by_cases both : ∃ r ∈ rs, ∃ t ∈ rs, (hv r).1 ≠ (hv t).1
  · obtain ⟨r,hr,t,ht,diff⟩ := both
    have far := cross N _ _ diff
    have w := bothCost N (hv r) (hv t) (List.mem_map_of_mem hr) (List.mem_map_of_mem ht)
    have bound := Nat.mul_le_mul_left m (Nat.le_trans far w)
    omega
  obtain ⟨x,y,e,tx,ty⟩ := splitRun tr
  subst rs
  rw [List.map_append,List.map_append]
  by_cases right : ∃ r ∈ x ++ y, (hv r).1=true
  · obtain ⟨r,hr,e⟩ := right
    have conf : ∀ a ∈ y, (hv a).1=true := by
      intro a ha
      apply Classical.byContradiction
      intro ne
      exact both ⟨a, by simp [ha], r, hr, by rw [e]; exact ne⟩
    exact Nat.le_trans (phaseLower N ty conf)
      (Nat.add_le_add (shortcut N (List.sublist_append_right _ _))
        (Nat.mul_le_mul_left m (shortcut N (List.sublist_append_right _ _))))
  have conf : ∀ a ∈ x, (hv a).1=false := by
    intro a ha
    cases e : (hv a).1 with
    | false => rfl
    | true => exact False.elim (right ⟨a,by simp [ha],e⟩)
  exact Nat.le_trans (phaseLower N tx conf)
    (Nat.add_le_add (shortcut N (List.sublist_append_left _ _))
      (Nat.mul_le_mul_left m (shortcut N (List.sublist_append_left _ _))))

theorem upper (hn : 2 ≤ N) :
    path (L (line N) walkers) (exampleInput (N*N) N) +
    (N*N)*path (H (line N) walkers) (exampleInput (N*N) N) ≤ 22*(N*N) := by
  apply Nat.le_trans (Nat.add_le_add (inputLight N (N*N) N (by omega))
    (Nat.mul_le_mul_left (N*N) (inputHeavy N (N*N) N)))
  obtain ⟨a,eq⟩ : ∃ a, N = a+2 := ⟨N-2,by omega⟩
  rw [eq,show 2*(a+2)-1 = 2*a+3 by omega]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_left_comm a 8, Nat.mul_comm a 4, Nat.mul_left_comm a 4]
  omega

-- Every natural constant fails for the same threshold, with an explicit metric and word.
theorem sharp (C : Nat) :
    ∃ (n : Nat) (fs : List F0), 2 ≤ n ∧ walkers.length = 8 ∧
      (∀ x y, (line n).d x y = 0 → x=y) ∧ (∀ f ∈ fs, good walkers 1 f) ∧
      ∀ rs : List R0, (rs.map Prod.fst).map Prod.fst = fs → (∀ r ∈ rs, served r) →
        C*(path (L (line n) walkers) fs + (n*n)*path (H (line n) walkers) fs) <
          lightLen (line n) rs + (n*n)*heavyLen (line n) (rs.map Prod.fst) := by
  let n := 22*C+2
  have hn : 2 ≤ n := by unfold n;omega
  refine ⟨n,exampleInput (n*n) n,hn,rfl,apart n hn,population _ _,?_⟩
  intro rs pr va
  have tr : tracks rs (exampleInput (n*n) n) := by
    rw [List.map_map] at pr
    exact ⟨pr,va⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (upper n hn))
  apply Nat.lt_of_lt_of_le _ (lower n tr)
  rw [← Nat.mul_assoc, Nat.mul_comm (n*n) (n-1)]
  exact Nat.mul_lt_mul_of_pos_right (by unfold n;omega) (Nat.mul_pos (by omega) (by omega))

end
end Sharp
#print axioms Sharp.sharp
