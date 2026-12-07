module
prelude
public import FrontierMaximalPath
public import Init.ByCases

@[expose] public section
namespace Erdos41.CanonicalDeletionPersistence

/-- Select an infinite tail avoiding the listed original indices. Each listed
index consumes at most one unit of rank slack, including repeated entries. -/
def skip (i : Nat) : List Nat → Nat → Nat
  | [],j => i+j
  | z::zs,j =>
    let g := skip i zs
    if g j<z then g j else g (j+1)

theorem skip_strict (i : Nat) (zs : List Nat) : ∀ j k,j<k → skip i zs j<skip i zs k := by
  induction zs with
  | nil => intro j k jk; simp only [skip]; omega
  | cons z zs ih =>
    intro j k jk
    have h := ih j k jk
    have h2 := ih j (k+1) (by omega)
    have h3 := ih (j+1) (k+1) (by omega)
    simp only [skip]
    split <;> split <;> omega

theorem skip_bounds (i : Nat) (zs : List Nat) (j : Nat) :
    i+j≤skip i zs j ∧ skip i zs j≤i+j+zs.length := by
  induction zs generalizing j with
  | nil => simp [skip]
  | cons z zs ih =>
    have low := ih j
    have high := ih (j+1)
    simp only [skip,List.length_cons]
    split <;> constructor <;> omega

theorem avoid (i : Nat) (zs : List Nat) (j : Nat) : skip i zs j∉zs := by
  induction zs generalizing j with
  | nil => simp
  | cons z zs ih =>
    have h := skip_strict i zs j (j+1) (by omega)
    simp only [skip,List.mem_cons]
    split
    · intro bad
      rcases bad with equal|old
      · omega
      · exact ih j old
    · intro bad
      rcases bad with equal|old
      · omega
      · exact ih (j+1) old

private theorem earlier {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (empty : s.row=[])
    (i a : Nat) (h : a∈(FrontierCanonicalPath.orbit s i).row) :
    ∃j,j<i ∧ FrontierCanonicalPath.seq s j=a := by
  induction i with
  | zero => simp [FrontierCanonicalPath.orbit,empty] at h
  | succ i ih =>
    change a∈FrontierCanonicalPath.seq s i::(FrontierCanonicalPath.orbit s i).row at h
    rcases List.mem_cons.mp h with rfl|old
    · exact ⟨i,Nat.lt_succ_self _,rfl⟩
    · obtain ⟨j,lt,eq⟩ := ih old
      exact ⟨j,by omega,eq⟩

/-- A missing value at its correct rank stays blocked after any finite
deletion of later selected indices for which the displayed rank slack holds. -/
theorem robust {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (empty : s.row=[])
    (i x : Nat) (above : ∀j,j<i → FrontierCanonicalPath.seq s j<x)
    (gap : x<FrontierCanonicalPath.seq s i) (zs : List Nat) (later : ∀j∈zs,i≤j)
    (slack : ∀j,FrontierCanonicalPath.seq s (i+j+zs.length) ≤ d (s.depth+i+j+2)) :
    ¬PrefixTransplant.B3 (fun y => y=x ∨ ∃j,j∉zs ∧ FrontierCanonicalPath.seq s j=y) := by
  intro B
  let f := FrontierCanonicalPath.seq s
  let r := (FrontierCanonicalPath.orbit s i).row
  let P := fun y => y=x ∨ ∃j,j∉zs ∧ f j=y
  obtain ⟨strict,cap,_⟩ := FrontierCanonicalPath.infinite s
  have old : ∀a∈r,P a ∧ a<x := by
    intro a ha
    obtain ⟨j,ji,eq⟩ := earlier s empty i a ha
    have kept : j∉zs := fun hj => Nat.not_le_of_gt ji (later j hj)
    exact ⟨Or.inr ⟨j,kept,eq⟩,eq ▸ above j ji⟩
  have inside : ∀a∈x::r,P a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hr
    · exact Or.inl rfl
    · exact (old a hr).1
  have eligible : FrontierViability.Eligible d (s.depth+i) r x := by
    refine ⟨fun a ha => (old a ha).2,Nat.le_trans (Nat.le_of_lt gap) (cap i),?_⟩
    exact fun u v hu hv => B u v (fun z hz => inside z (hu z hz)) (fun z hz => inside z (hv z hz))
  have mono (a b : Nat) (ab : a≤b) : f a≤f b := by
    rcases Nat.eq_or_lt_of_le ab with rfl|lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (strict a b lt)
  have alive : FrontierViability.Viable d (s.depth+i+1) (x::r) := by
    apply FrontierMaximalPath.tail_viable (P:=P) B d _ (x::r) (fun j => f (skip i zs j)) inside
    · intro j
      exact Or.inr ⟨skip i zs j,avoid i zs j,rfl⟩
    · intro a ha
      have start : i≤skip i zs 0 := by simpa only [Nat.add_zero] using (skip_bounds i zs 0).1
      have large : x<f (skip i zs 0) := Nat.lt_of_lt_of_le gap (mono i _ start)
      rcases List.mem_cons.mp ha with rfl|hr
      · exact large
      · exact Nat.lt_trans (old a hr).2 large
    · intro j k jk
      exact strict _ _ (skip_strict i zs j k jk)
    · intro j
      have h := Nat.le_trans (mono _ _ (skip_bounds i zs j).2) (slack j)
      have eq : s.depth+i+1+j+1=s.depth+i+j+2 := by omega
      rw [eq]
      exact h
  exact Nat.not_le_of_lt gap (FrontierCanonicalPath.least_next s i x eligible alive)

/-- One later deletion is permitted under the original pointwise deadline. -/
theorem one {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (empty : s.row=[])
    (i x q : Nat) (above : ∀j,j<i → FrontierCanonicalPath.seq s j<x)
    (gap : x<FrontierCanonicalPath.seq s i) (late : i≤q) :
    ¬PrefixTransplant.B3 (fun y => y=x ∨ ∃j,j∉[q] ∧ FrontierCanonicalPath.seq s j=y) := by
  apply robust s empty i x above gap [q]
  · intro j hj
    have eq : j=q := by simpa using hj
    simpa only [eq] using late
  · intro j
    obtain ⟨_,cap,_⟩ := FrontierCanonicalPath.infinite s
    have h := cap (i+j+1)
    have eq : s.depth+(i+j+1)+1=s.depth+i+j+2 := by omega
    simpa only [List.length_cons,List.length_nil,eq] using h

end Erdos41.CanonicalDeletionPersistence
#print axioms Erdos41.CanonicalDeletionPersistence.robust
#print axioms Erdos41.CanonicalDeletionPersistence.one
