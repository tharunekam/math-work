import Mathlib

/-! Connected physical sector trees with prescribed counts in a finite
biregular bipartite multigraph. Weights count the actual corridor lifts. -/
namespace W112.MooreSectorTrees

variable {A B : Type*}

/-- Each step adds a new terminal with one actual adjacent old terminal. -/
inductive Grown [DecidableEq A] [DecidableEq B] (w : A → B → ℕ) : Finset A → Finset B → Prop where
  | start (a : A) : Grown w {a} ∅
  | add_left {s t a b} : Grown w s t → a∉s → b∈t → 0<w a b → Grown w (insert a s) t
  | add_right {s t a b} : Grown w s t → a∈s → b∉t → 0<w a b → Grown w s (insert b t)

def neighbors [Fintype B] (w : A → B → ℕ) (s : Finset A) : Finset B :=
  Finset.univ.filter fun b => ∃ a ∈ s, 0<w a b

private theorem in_neighbors [Fintype B] {w : A → B → ℕ} {s : Finset A} {b : B} :
    b∈neighbors w s ↔ ∃ a∈s,0<w a b := by simp [neighbors]

private theorem outside_zero [Fintype B] {w : A → B → ℕ} {s : Finset A} {b : B}
    (hn : b∉neighbors w s) : ∑ a ∈ s,w a b=0 := by
  apply Finset.sum_eq_zero
  intro a ha
  by_contra nz
  exact hn (in_neighbors.mpr ⟨a,ha,Nat.pos_of_ne_zero nz⟩)

private theorem count_rows [Fintype B] (w : A → B → ℕ) {q : ℕ} (row : ∀ a, ∑ b,w a b=q)
    (s : Finset A) : s.card*q=∑ b∈neighbors w s,∑ a∈s,w a b := by
  calc
    s.card*q = ∑ a∈s,q := by simp
    _ = ∑ a∈s,∑ b,w a b := by simp_rw [row]
    _ = ∑ b,∑ a∈s,w a b := Finset.sum_comm
    _ = _ := (Finset.sum_subset (Finset.subset_univ _) (fun b _ hn => outside_zero hn)).symm

theorem neighbor_capacity [Fintype A] [Fintype B] (w : A → B → ℕ) {p q : ℕ}
    (row : ∀ a,∑ b,w a b=q) (col : ∀ b,∑ a,w a b=p) (s : Finset A) :
    s.card*q ≤ (neighbors w s).card*p := by
  rw [count_rows w row]
  calc
    _ ≤ ∑ b∈neighbors w s,p := by
      apply Finset.sum_le_sum
      intro b _
      rw [←col b]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros;omega)
    _ = _ := by simp

/-- Coprimality forces a common neighbour across every nontrivial cut. -/
theorem cross_cut [Fintype A] [Fintype B] (w : A → B → ℕ) {p q : ℕ} (cop : Nat.Coprime p q)
    (row : ∀ a,∑ b,w a b=q) (col : ∀ b,∑ a,w a b=p)
    {s : Finset A} (pos : 0<s.card) (small : s.card<p) :
    ∃ a∈s,∃ c∉s,∃ b,0<w a b ∧ 0<w c b := by
  by_contra h
  have filled (b : B) (hb : b∈neighbors w s) : ∑ a∈s,w a b=p := by
    obtain ⟨a,ha,hb'⟩ := in_neighbors.mp hb
    rw [←col b]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    by_contra nz
    exact h ⟨a,ha,c,hc,b,hb',Nat.pos_of_ne_zero nz⟩
  have eq : s.card * q = (neighbors w s).card * p := by
    rw [count_rows w row,Finset.sum_congr rfl filled]
    simp
  have hd : p ∣ q * s.card := ⟨(neighbors w s).card,by simpa only [Nat.mul_comm] using eq⟩
  have hs := cop.dvd_of_dvd_mul_left hd
  exact (Nat.not_le_of_gt small) (Nat.le_of_dvd pos hs)

/-- Grow x left terminals and at most x−1 right terminals, preserving a
literal spanning tree at every leaf addition. -/
theorem grow_left [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (w : A → B → ℕ) {p q : ℕ} (cop : Nat.Coprime p q)
    (row : ∀ a,∑ b,w a b=q) (col : ∀ b,∑ a,w a b=p) (a₀ : A)
    (i : ℕ) (bound : i+1 ≤ p) :
    ∃ s : Finset A,∃ t : Finset B,Grown w s t ∧ s.card=i+1 ∧ t.card ≤ i ∧ t ⊆ neighbors w s := by
  induction i with
  | zero =>
    exact ⟨{a₀},∅,Grown.start a₀,by simp,by simp,Finset.empty_subset _⟩
  | succ i ih =>
    obtain ⟨s,t,tree,sz,tz,sub⟩ := ih (by omega)
    obtain ⟨a,ha,c,hc,b,ab,cb⟩ := cross_cut w cop row col (s:=s) (by omega) (by omega)
    have next : Grown w s (insert b t) := by
      by_cases old : b∈t
      · rwa [Finset.insert_eq_of_mem old]
      · exact Grown.add_right tree ha old ab
    refine ⟨insert c s,insert b t,Grown.add_left next hc (Finset.mem_insert_self _ _) cb,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hc,sz]
    · have h := Finset.card_insert_le b t
      omega
    · intro v hv
      rcases Finset.mem_insert.mp hv with eq | old
      · exact eq ▸ in_neighbors.mpr ⟨c,Finset.mem_insert_self _ _,cb⟩
      · obtain ⟨u,hu,ok⟩ := in_neighbors.mp (sub old)
        exact in_neighbors.mpr ⟨u,Finset.mem_insert_of_mem hu,ok⟩

private theorem grow_right [Fintype B] [DecidableEq A] [DecidableEq B] (w : A → B → ℕ) {s : Finset A} {t : Finset B}
    (tree : Grown w s t) (sub : t ⊆ neighbors w s) (k : ℕ)
    (enough : t.card+k≤(neighbors w s).card) :
    ∃ u : Finset B,Grown w s u ∧ u.card=t.card+k := by
  induction k with
  | zero => exact ⟨t,tree,by simp⟩
  | succ k ih =>
    obtain ⟨u,grown,size⟩ := ih (by omega)
    have h : ¬neighbors w s ⊆ u := by
      intro incl
      have cnt := Finset.card_le_card incl
      omega
    obtain ⟨b,hb,hbu⟩ := Finset.not_subset.mp h
    obtain ⟨a,ha,ok⟩ := in_neighbors.mp hb
    exact ⟨insert b u,Grown.add_right grown ha hbu ok,by rw [Finset.card_insert_of_notMem hbu,size] <;> omega⟩

/-- Terminal counts that satisfy the capacity inequality and connectivity
lower bound occur together in an actual connected sector tree. -/
theorem connected_counts [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (w : A → B → ℕ) {p q : ℕ} (hp : 0<p) (cop : Nat.Coprime p q)
    (row : ∀ a,∑ b,w a b=q) (col : ∀ b,∑ a,w a b=p) (a₀ : A)
    (i y : ℕ) (bound : i+1 ≤ p) (space : i ≤ y) (budget : y*p≤(i+1)*q) :
    ∃ s : Finset A,∃ t : Finset B,Grown w s t ∧ s.card=i+1 ∧ t.card=y := by
  obtain ⟨s,t,tree,sz,tz,sub⟩ := grow_left w cop row col a₀ i bound
  have cap := neighbor_capacity w row col s
  rw [sz] at cap
  have avail : y≤(neighbors w s).card :=
    Nat.le_of_mul_le_mul_right (budget.trans cap) hp
  obtain ⟨u,grown,size⟩ := grow_right w tree sub (y-t.card) (by omega)
  exact ⟨s,u,grown,sz,by omega⟩

end W112.MooreSectorTrees
