module

prelude
public import Init.ByCases
public import Init.Data.List.Erase
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Count
public import Init.Omega

public section

namespace Erdős142.Hitting

abbrev Rows := List (List Nat)

/-- At least one member of every row is absent from the putative chosen set. -/
def Hits (removed : List Nat) (rows : Rows) : Prop :=
  ∀ edge ∈ rows, ∃ j ∈ edge, j ∈ removed

/-- After deleting the chosen vertex, only constraints not containing it remain. -/
def residual (v : Nat) (rows : Rows) : Rows :=
  rows.filter fun edge => !edge.contains v

theorem residual_hits {removed : List Nat} {edge : List Nat} {rows : Rows}
    (holds : Hits removed (edge :: rows)) (v : Nat) :
    Hits (removed.erase v) (residual v rows) := by
  intro e he
  obtain ⟨origin, untouched⟩ := List.mem_filter.mp he
  obtain ⟨w, member, deleted⟩ := holds e (List.mem_cons_of_mem edge origin)
  have different : w ≠ v := by
    intro same
    subst w
    have denied : v ∉ e := by simpa using untouched
    exact denied member
  exact ⟨w, member, (List.mem_erase_of_ne different).mpr deleted⟩

/-- Branch on deleting one of the vertices of an unhit constraint. The callback
    may close the branch with independently justified packing or capacity bounds. -/
def reject {State : Type} (remove : State → Nat → State)
    (cutoff : State → Nat → Rows → Bool) : Nat → State → Rows → Bool
  | 0, state, rows => cutoff state 0 rows || !rows.isEmpty
  | k+1, state, [] => cutoff state (k+1) []
  | k+1, state, edge::rows =>
    cutoff state (k+1) (edge::rows) ||
      edge.all (fun v => reject remove cutoff k (remove state v) (residual v rows))

/-- Rejection rules out any valid list of deletions within the initial budget.
    Validity can carry the set of still available sites or any other invariant. -/
theorem reject_sound {State : Type} (remove : State → Nat → State)
    (cutoff : State → Nat → Rows → Bool) (Valid : State → List Nat → Prop)
    (remove_valid : ∀ state removed v, Valid state removed → v ∈ removed →
      Valid (remove state v) (removed.erase v))
    (cutoff_sound : ∀ state budget rows removed, cutoff state budget rows = true →
      removed.length ≤ budget → Valid state removed → Hits removed rows → False)
    (budget : Nat) (state : State) (rows : Rows) (removed : List Nat)
    (proof : reject remove cutoff budget state rows = true)
    (short : removed.length ≤ budget) (valid : Valid state removed)
    (holds : Hits removed rows) : False := by
  induction budget generalizing state rows removed with
  | zero =>
    simp only [reject, Bool.or_eq_true] at proof
    rcases proof with close | nonempty
    · exact cutoff_sound state 0 rows removed close short valid holds
    · have empty : removed = [] := List.length_eq_zero_iff.mp (by omega)
      cases rows with
      | nil => simp at nonempty
      | cons e es =>
        obtain ⟨v, _, impossible⟩ := holds e List.mem_cons_self
        simp [empty] at impossible
  | succ k ih =>
    cases rows with
    | nil => exact cutoff_sound state (k+1) [] removed proof short valid holds
    | cons edge rows =>
      simp only [reject, Bool.or_eq_true] at proof
      rcases proof with close | descend
      · exact cutoff_sound state (k+1) _ removed close short valid holds
      · obtain ⟨v, incident, used⟩ := holds edge List.mem_cons_self
        have smaller : (removed.erase v).length ≤ k := by
          rw [List.length_erase_of_mem used]
          omega
        exact ih (remove state v) (residual v rows) (removed.erase v)
          (List.all_eq_true.mp descend v incident) smaller
          (remove_valid state removed v valid used) (residual_hits holds v)

private def noCut (_ : Unit) (_ : Nat) (_ : Rows) := false
private def trivialRemove (_ : Unit) (_ : Nat) := ()

/-- All three edges cannot be hit by one deletion. Two deletions suffice. -/
example : reject trivialRemove noCut 1 () [[0,1],[1,2],[0,2]] = true := by decide +kernel
example : reject trivialRemove noCut 2 () [[0,1],[1,2],[0,2]] = false := by decide +kernel

end Erdős142.Hitting

namespace Erdős142.Hitting

/-- Select a family of pairwise disjoint constraints in the same order as the
physical search. Sites already used by an earlier member cannot appear again. -/
def packing (used : List Nat) : Rows → Rows
  | [] => []
  | edge :: rows =>
    if edge.all (fun j => !used.contains j) then
      edge :: packing (edge ++ used) rows
    else
      packing used rows

theorem packing_mem {edge : List Nat} {rows : Rows} {used : List Nat}
    (inPack : edge ∈ packing used rows) :
    edge ∈ rows ∧ ∀ j ∈ edge, j ∉ used := by
  induction rows generalizing used with
  | nil => simp [packing] at inPack
  | cons first rest ih =>
    simp only [packing] at inPack
    split at inPack
    next eligible =>
      rcases List.mem_cons.mp inPack with same | tail
      · subst edge
        refine ⟨List.mem_cons_self, ?_⟩
        intro j hj
        have avoids := List.all_eq_true.mp eligible j hj
        simpa using avoids
      · obtain ⟨inside, separate⟩ := ih tail
        exact ⟨List.mem_cons_of_mem first inside, fun j hj hu =>
          separate j hj (List.mem_append_right first hu)⟩
    next =>
      obtain ⟨inside, separate⟩ := ih inPack
      exact ⟨List.mem_cons_of_mem first inside, separate⟩

/-- Every absent site can hit at most one retained constraint. This justifies
closing the branch when the greedy packing exceeds the deletion budget. -/
theorem packing_length_le {rows : Rows} {used removed : List Nat}
    (holds : Hits removed (packing used rows)) :
    (packing used rows).length ≤ removed.length := by
  induction rows generalizing used removed with
  | nil => simp [packing]
  | cons first rest ih =>
    simp only [packing] at holds ⊢
    cases eligible : first.all (fun j => !used.contains j) with
    | true =>
      simp only [eligible, if_true] at holds ⊢
      obtain ⟨v, inFirst, deleted⟩ := holds first List.mem_cons_self
      have tail : Hits (removed.erase v) (packing (first ++ used) rest) := by
        intro e he
        obtain ⟨w, inEdge, willDelete⟩ := holds e (List.mem_cons_of_mem first he)
        have different : w ≠ v := by
          intro same
          subst w
          exact (packing_mem he).2 v inEdge (List.mem_append_left used inFirst)
        exact ⟨w, inEdge, (List.mem_erase_of_ne different).mpr willDelete⟩
      have shorter := ih tail
      rw [List.length_erase_of_mem deleted] at shorter
      have positive : 0 < removed.length := List.length_pos_of_mem deleted
      simp only [List.length_cons]
      omega
    | false =>
      have disabled : (false : Bool) ≠ true := by decide
      simp only [eligible, if_neg disabled] at holds ⊢
      exact ih holds

theorem packing_cutoff {rows : Rows} {used removed : List Nat} {budget : Nat}
    (exceeds : budget < (packing used rows).length) (within : removed.length ≤ budget)
    (holds : Hits removed rows) : False := by
  have hits : Hits removed (packing used rows) := fun e he => holds e (packing_mem he).1
  have bound := packing_length_le hits
  omega

example : (packing [] [[1,2],[1,3],[4,5]]).length = 2 := by decide +kernel

end Erdős142.Hitting

namespace Erdős142.PhysicalEdges

/-- A chosen set has no four equally spaced sites inside the physical interval. -/
def Free (s : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d, 0 < d → a + 3*d < n →
    s a = true → s (a+d) = true → s (a+2*d) = true → s (a+3*d) = true → False

def terms (a d : Nat) : List Nat := [a, a+d, a+2*d, a+3*d]

/-- Cross-boundary constraints are recorded in coordinates local to the right half. -/
def rightRow (width a d : Nat) : List Nat :=
  ((terms a d).filter (fun j => decide (width ≤ j))).map (fun j => j-width)

def missing (s : Nat → Bool) (width right : Nat) : List Nat :=
  (List.range right).filter (fun j => !s (width+j))

/-- Every induced right row is hit by an absent right site of the physical board. -/
theorem rightRow_hit {s : Nat → Bool} {width right a d : Nat}
    (hf : Free s (width+right)) (positive : 0 < d) (inside : a+3*d < width+right)
    (fixed : ∀ j ∈ terms a d, j < width → s j = true) :
    ∃ j ∈ rightRow width a d, j ∈ missing s width right := by
  have absent : ∃ j ∈ terms a d, s j = false := by
    apply Classical.byContradiction
    intro h
    have allChosen : ∀ j ∈ terms a d, s j = true := by
      intro j hj
      cases val : s j with
      | false => exact False.elim (h ⟨j, hj, val⟩)
      | true => rfl
    exact hf a d positive inside
      (allChosen a (by simp [terms])) (allChosen (a+d) (by simp [terms]))
      (allChosen (a+2*d) (by simp [terms])) (allChosen (a+3*d) (by simp [terms]))
  obtain ⟨j, member, off⟩ := absent
  have rightSide : width ≤ j := by
    by_cases le : width ≤ j
    · exact le
    · have on := fixed j member (by omega)
      simp [off] at on
  have bound : j ≤ a+3*d := by
    simp [terms] at member
    rcases member with rfl | rfl | rfl | rfl <;> omega
  refine ⟨j-width, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨j, List.mem_filter.mpr ⟨member, by simpa using rightSide⟩, rfl⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    have cancel : width+(j-width) = j := by omega
    simp [cancel,off]

/-- A family of cross or all-right progressions induces a hitting-set instance. -/
theorem missing_hits {s : Nat → Bool} {width right : Nat} {progressions : List (Nat × Nat)}
    (hf : Free s (width+right))
    (valid : ∀ e ∈ progressions, 0 < e.2 ∧ e.1+3*e.2 < width+right ∧
      ∀ j ∈ terms e.1 e.2, j < width → s j = true) :
    Hitting.Hits (missing s width right)
      (progressions.map (fun e => rightRow width e.1 e.2)) := by
  intro row hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hd, within, prescribed⟩ := valid e he
  exact rightRow_hit hf hd within prescribed

end Erdős142.PhysicalEdges

namespace Erdős142.PhysicalEdges

private theorem partition_count (s : Nat → Bool) (xs : List Nat) :
    (xs.filter (fun i => !s i)).length + xs.countP s = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : s a <;> simp [h] <;> omega

def chosenCount (s : Nat → Bool) (width right : Nat) : Nat :=
  (List.range right).countP (fun j => s (width+j))

theorem missing_add_chosen (s : Nat → Bool) (width right : Nat) :
    (missing s width right).length + chosenCount s width right = right := by
  simpa only [missing,chosenCount,List.length_range] using
    partition_count (fun j => s (width+j)) (List.range right)

private def packCut (_ : Unit) (budget : Nat) (rows : Hitting.Rows) : Bool :=
  decide (budget < (Hitting.packing [] rows).length)

/-- The proof-producing decision procedure combines the deletion branching
principle and the disjoint-constraint lower bound. -/
def rejects (budget : Nat) (rows : Hitting.Rows) : Bool :=
  Hitting.reject (fun (_ : Unit) _ => ()) packCut budget () rows

theorem rejects_sound {budget : Nat} {rows : Hitting.Rows} {removed : List Nat}
    (rejected : rejects budget rows = true) (short : removed.length ≤ budget)
    (hits : Hitting.Hits removed rows) : False := by
  apply Hitting.reject_sound (fun (_ : Unit) _ => ()) packCut
      (fun _ _ => True) (fun _ _ _ _ _ => True.intro) ?_
      budget () rows removed rejected short True.intro hits
  intro _ n es xs over bound _ holds
  exact Hitting.packing_cutoff (of_decide_eq_true over) bound holds

/-- An accepted finite search directly bounds the number of physically chosen
sites to the right of a fixed left part. -/
theorem physical_capacity {s : Nat → Bool} {width right k : Nat}
    {progressions : List (Nat × Nat)} (hf : Free s (width + right))
    (kFits : k ≤ right)
    (valid : ∀ e ∈ progressions, 0 < e.2 ∧ e.1+3*e.2 < width+right ∧
      ∀ j ∈ terms e.1 e.2, j < width → s j = true)
    (rejected : rejects (right-k)
      (progressions.map (fun e => rightRow width e.1 e.2)) = true) :
    chosenCount s width right < k := by
  have partition := missing_add_chosen s width right
  by_cases enough : k ≤ chosenCount s width right
  · exact False.elim (rejects_sound rejected (by omega) (missing_hits hf valid))
  · omega

example : rejects 0 [[0,1,2,3]] = true := by decide +kernel
example : rejects 1 [[0,1,2,3]] = false := by decide +kernel

end Erdős142.PhysicalEdges

#print axioms Erdős142.Hitting.packing_cutoff
#print axioms Erdős142.PhysicalEdges.missing_hits
#print axioms Erdős142.PhysicalEdges.physical_capacity
