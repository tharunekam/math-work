import FleetHelpers.Marked404

namespace FleetHelpers.RepeatedDeletion

def neighborCount (r : α → α → Bool) (x : α) : List α → Nat
  | [] => 0
  | y :: rest => (if r x y then 1 else 0) + neighborCount r x rest

def degreeSum (m : α → Bool) (r : α → α → Bool) (roster : List α) : List α → Nat
  | [] => 0
  | x :: rest => (if m x then neighborCount r x roster else 0) + degreeSum m r roster rest

def markedNeighbors (m : α → Bool) (r : α → α → Bool) (v : α) : List α → Nat
  | [] => 0
  | x :: rest => (if m x && r v x then 1 else 0) + markedNeighbors m r v rest

def firstMarkedPairs (m : α → Bool) (r : α → α → Bool) (v : α) :
    List α → List (Bool × Bool)
  | [] => []
  | x :: rest => if r v x then (m v, m x) :: firstMarkedPairs m r v rest
      else firstMarkedPairs m r v rest

def allMarkedPairs (m : α → Bool) (r : α → α → Bool) :
    List α → List (Bool × Bool)
  | [] => []
  | v :: rest => firstMarkedPairs m r v rest ++ allMarkedPairs m r rest

theorem markedPair_append (xs ys : List (Bool × Bool)) :
    markedPairIncidences (xs ++ ys) = markedPairIncidences xs + markedPairIncidences ys := by
  induction xs with
  | nil => simp [markedPairIncidences]
  | cons x rest ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.cons_append, markedPairIncidences, ih]
    omega

theorem firstPair_incidence (m : α → Bool) (r : α → α → Bool) (v : α) (xs : List α) :
    markedPairIncidences (firstMarkedPairs m r v xs) =
      (if m v then neighborCount r v xs else 0) + markedNeighbors m r v xs := by
  induction xs with
  | nil => simp [firstMarkedPairs, markedPairIncidences, neighborCount, markedNeighbors]
  | cons x rest ih =>
    cases h₁ : r v x <;> cases h₂ : m v <;> cases h₃ : m x <;>
      simp [firstMarkedPairs, markedPairIncidences, neighborCount, markedNeighbors,
        h₁,h₂,h₃, ih] at * <;> omega

theorem degreeSum_extend (m : α → Bool) (r : α → α → Bool)
    (sym : ∀ x y, r x y = r y x) (v : α) (roster xs : List α) :
    degreeSum m r (v :: roster) xs =
      degreeSum m r roster xs + markedNeighbors m r v xs := by
  induction xs with
  | nil => simp [degreeSum, markedNeighbors]
  | cons x rest ih =>
    have eq := sym x v
    cases h₁ : r v x <;> cases h₂ : m x <;>
      simp [degreeSum, neighborCount, markedNeighbors, ih, eq, h₁,h₂] <;> omega

/-- Both sides count marked endpoints of unordered distinct pairs of list positions.
    If the input has no duplicate vertices, each edge is represented once. -/
theorem graph_marked_handshake (m : α → Bool) (r : α → α → Bool)
    (sym : ∀ x y, r x y = r y x) (diag : ∀ x, r x x = false) (xs : List α) :
    degreeSum m r xs xs = markedPairIncidences (allMarkedPairs m r xs) := by
  induction xs with
  | nil => simp [degreeSum, allMarkedPairs, markedPairIncidences]
  | cons x rest ih =>
    simp only [degreeSum, allMarkedPairs, markedPair_append, firstPair_incidence,
      degreeSum_extend m r sym x rest rest, neighborCount, diag, ih]
    cases m x <;> simp <;> omega

theorem rowOccurrences_404 (d : α → α → Nat) (x : α) (vertices : List α) :
    occurrences 404 (vertices.map (d x)) =
      neighborCount (fun u v => decide (d u v = 404)) x vertices := by
  induction vertices with
  | nil => rfl
  | cons y rest ih =>
    by_cases hy : d x y = 404 <;> simp [occurrences, neighborCount, ih, hy]

def markedDeletionRows (m : α → Bool) (d : α → α → Nat) (roster : List α) :
    List α → List (List Nat)
  | [] => []
  | x :: tail => if m x then roster.map (d x) :: markedDeletionRows m d roster tail
      else markedDeletionRows m d roster tail

theorem markedRows_degreeSum (m : α → Bool) (d : α → α → Nat) (roster xs : List α) :
    ((markedDeletionRows m d roster xs).map (occurrences 404)).sum =
      degreeSum m (fun u v => decide (d u v = 404)) roster xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases h : m x <;> simp [markedDeletionRows, degreeSum, h, ih, rowOccurrences_404]

/-- A padded diagonal entry different from 404 contributes zero. -/
theorem deletion_marked_handshake (m : α → Bool) (d : α → α → Nat)
    (sym : ∀ x y, d x y = d y x) (diag : ∀ x, d x x ≠ 404) (xs : List α) :
    ((markedDeletionRows m d xs xs).map (occurrences 404)).sum =
      markedPairIncidences (allMarkedPairs m (fun u v => decide (d u v = 404)) xs) := by
  rw [markedRows_degreeSum]
  apply graph_marked_handshake
  · intro x y
    rw [sym x y]
  · intro x
    simp [diag]

end FleetHelpers.RepeatedDeletion

#print axioms FleetHelpers.RepeatedDeletion.graph_marked_handshake
#print axioms FleetHelpers.RepeatedDeletion.deletion_marked_handshake
