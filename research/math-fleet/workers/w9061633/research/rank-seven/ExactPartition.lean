import Init.Data.List.Perm

/-! Choose the first uncovered incidence pair and one admissible block
containing it. This search reaches every unordered exact cover. -/
namespace E19Seven

def rest (cells : Nat → List Nat) (r : Nat) (qs : List Nat) :=
  qs.filter (fun p => decide (p ∉ cells r))

theorem in_rest (cells : Nat → List Nat) (r p : Nat) (qs : List Nat) :
    p∈rest cells r qs ↔ p∈qs ∧ p∉cells r := by simp [rest]

def eligible (cells : Nat → List Nat) (q r : Nat) (qs : List Nat) : Bool :=
  decide (q∈cells r) && (cells r).all (fun p => decide (p∈qs))

def partitions (choices : List Nat) (cells : Nat → List Nat) :
    Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => [[]]
  | n+1, q :: qs =>
    choices.flatMap fun r =>
      if eligible cells q r (q::qs) then
        (partitions choices cells n (rest cells r (q::qs))).map (r :: ·)
      else []

structure Covers (choices : List Nat) (cells : Nat → List Nat)
    (qs rows : List Nat) : Prop where
  nodup : rows.Nodup
  allowed : ∀ r∈rows,r∈choices
  nonempty : ∀ r∈rows,∃ p,p∈cells r
  inside : ∀ r∈rows,∀ p∈cells r,p∈qs
  covered : ∀ p∈qs,∃ r∈rows,p∈cells r
  unique : ∀ a∈rows,∀ b∈rows,∀ p,p∈cells a → p∈cells b → a=b

private theorem no_rows {choices cells qs rows} (ex : Covers choices cells qs rows)
    (empty : qs=[]) : rows=[] := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    obtain ⟨p,h⟩ := ex.nonempty r (by simp)
    have bad := ex.inside r (by simp) p h
    rw [empty] at bad
    cases bad

private theorem remove_row {choices cells qs rows r} (ex : Covers choices cells qs rows)
    (hr : r∈rows) :
    Covers choices cells (rest cells r qs) (rows.erase r) := by
  refine ⟨ex.nodup.erase r,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact ex.allowed a (List.mem_of_mem_erase ha)
  · intro a ha
    exact ex.nonempty a (List.mem_of_mem_erase ha)
  · intro a ha p hp
    have hra := List.mem_of_mem_erase ha
    apply (in_rest _ _ _ _).2
    refine ⟨ex.inside a hra p hp,?_⟩
    intro inR
    have eq := ex.unique a hra r hr p hp inR
    exact ex.nodup.not_mem_erase (eq ▸ ha)
  · intro p hp
    obtain ⟨pq,out⟩ := (in_rest _ _ _ _).1 hp
    obtain ⟨a,ha,pa⟩ := ex.covered p pq
    have ne : a≠r := fun eq => out (eq ▸ pa)
    exact ⟨a,(List.mem_erase_of_ne ne).2 ha,pa⟩
  · intro a ha b hb
    exact ex.unique a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)

theorem exact_partition_visited (choices : List Nat) (cells : Nat → List Nat)
    (fuel : Nat) (qs rows : List Nat) (room : rows.length≤fuel)
    (ex : Covers choices cells qs rows) :
    ∃ found∈partitions choices cells fuel qs, found.Perm rows := by
  induction fuel generalizing qs rows with
  | zero =>
    cases rows with
    | nil =>
      cases qs with
      | nil => exact ⟨[],by simp [partitions],List.Perm.refl _⟩
      | cons q qs =>
        obtain ⟨_,h,_⟩ := ex.covered q (by simp)
        cases h
    | cons r rows => simp at room
  | succ fuel ih =>
    cases qs with
    | nil =>
      have empty := no_rows ex rfl
      subst rows
      exact ⟨[],by simp [partitions],List.Perm.refl _⟩
    | cons q qs =>
      obtain ⟨r,hr,hit⟩ := ex.covered q (by simp)
      have eligibleRow : eligible cells q r (q::qs)=true := by
        simp [eligible,hit,List.all_eq_true]
        intro x hx
        exact List.mem_cons.mp (ex.inside r hr x hx)
      have len := List.length_erase_of_mem hr
      have smaller : (rows.erase r).length≤fuel := by omega
      obtain ⟨found,hfound,perm⟩ := ih (rest cells r (q::qs)) (rows.erase r) smaller (remove_row ex hr)
      refine ⟨r::found,?_,(perm.cons r).trans (List.perm_cons_erase hr).symm⟩
      apply List.mem_flatMap.mpr
      refine ⟨r,ex.allowed r hr,?_⟩
      rw [if_pos eligibleRow]
      exact List.mem_map.mpr ⟨found,hfound,rfl⟩

end E19Seven
#print axioms E19Seven.exact_partition_visited
