import Std

namespace WheelGap

variable {α : Type} [DecidableEq α]

/-- Deleting one phase in the old wheel retains precisely the two ends of this block. -/
def IsNewGap (phase left right : α) (inside : List α) : Prop :=
  left ≠ phase ∧ right ≠ phase ∧ ∀ x ∈ inside, x = phase

/-- Both the linear order and repeated residue classes are retained in a block. -/
def survivors (phase : α) (word : List α) : List α :=
  word.filter fun x => decide (x ≠ phase)

theorem survivors_eq_ends_iff (phase left right : α) (inside : List α) :
    survivors phase (left :: (inside ++ [right])) = [left, right] ↔
      IsNewGap phase left right inside := by
  constructor
  · intro h
    have retained {x : α} (hx : x ∈ [left, right]) : x ≠ phase := by
      rw [← h] at hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hleft := retained (x := left) (by simp)
    have hright := retained (x := right) (by simp)
    have htail : survivors phase inside ++ [right] = [right] := by
      simpa [survivors, List.filter_append, hleft, hright] using h
    have hl := congrArg List.length htail
    have hz : (survivors phase inside).length = 0 := by simpa using hl
    have hempty := List.length_eq_zero_iff.mp hz
    refine ⟨hleft, hright, ?_⟩
    intro x hx
    by_cases hp : x = phase
    · exact hp
    · have hm : x ∈ survivors phase inside :=
        List.mem_filter.mpr ⟨hx, by simpa using hp⟩
      rw [hempty] at hm
      cases hm
  · rintro ⟨hleft, hright, hin⟩
    have hempty : survivors phase inside = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [hin x hx]
    simpa [survivors, List.filter_append, hleft, hright] using
      congrArg (fun w : List α => left :: (w ++ [right])) hempty

/-- Once the first internal old residue is fixed, only its phase can be deleted. -/
theorem joined_phase_iff (phase left right first : α) (rest : List α) :
    IsNewGap phase left right (first :: rest) ↔
      first = phase ∧ IsNewGap first left right (first :: rest) := by
  constructor
  · intro h
    have hp := h.2.2 first (by simp)
    subst phase
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact h

def occurrences (value : α) (phases : List α) : Nat :=
  phases.countP fun phase => decide (value = phase)

def unjoinedCount (left right : α) (phases : List α) : Nat :=
  phases.countP fun phase => decide (left ≠ phase ∧ right ≠ phase)

/-- Exact conservation for any finite list of phases, including repeated ones. -/
theorem unjoined_conservation (left right : α) (phases : List α) :
    unjoinedCount left right phases + occurrences left phases +
      (if left = right then 0 else occurrences right phases) = phases.length := by
  by_cases same : left = right
  · subst right
    induction phases with
    | nil => simp [unjoinedCount, occurrences]
    | cons c cs ih =>
      by_cases hc : left = c <;>
        simp [unjoinedCount, occurrences, List.countP_cons, hc] at * <;> omega
  · induction phases with
    | nil => simp [unjoinedCount, occurrences]
    | cons c cs ih =>
      by_cases hl : left = c
      · subst c
        have hr := Ne.symm same
        simp [unjoinedCount, occurrences, List.countP_cons, same, hr] at * <;> omega
      · by_cases hr : right = c <;>
          simp [unjoinedCount, occurrences, List.countP_cons, same, hl, hr] at * <;> omega

/-- A complete phase traversal emits q−1 or q−2 unchanged copies. -/
theorem unjoined_full_traversal (left right : α) (phases : List α)
    (complete : ∀ a, occurrences a phases = 1) :
    unjoinedCount left right phases =
      phases.length - (if left = right then 1 else 2) := by
  have h := unjoined_conservation left right phases
  by_cases he : left = right <;> simp [he, complete] at * <;> omega

noncomputable def joinedCount (left right : α) (inside phases : List α) : Nat := by
  classical
  exact phases.countP fun phase => decide (IsNewGap phase left right inside)

/-- Exact multiplicity for a nonempty internal block over arbitrary phase samples. -/
theorem joined_count (left right first : α) (rest phases : List α) :
    joinedCount left right (first :: rest) phases =
      if left ≠ first ∧ right ≠ first ∧ rest.all (fun x => decide (x = first)) then
        occurrences first phases else 0 := by
  classical
  have test : IsNewGap first left right (first :: rest) ↔
      left ≠ first ∧ right ≠ first ∧ rest.all (fun x => decide (x = first)) := by
    simp [IsNewGap, List.all_eq_true]
  by_cases good : IsNewGap first left right (first :: rest)
  · have hp (c : α) : decide (IsNewGap c left right (first :: rest)) = decide (first = c) := by
      rw [propext (joined_phase_iff c left right first rest)]
      simp [good]
    simp [joinedCount, occurrences, test.mp good, hp]
  · have hp (c : α) : decide (IsNewGap c left right (first :: rest)) = false := by
      rw [propext (joined_phase_iff c left right first rest)]
      simp [good]
    simp [joinedCount, mt test.mpr good, hp]

#print axioms survivors_eq_ends_iff
#print axioms joined_phase_iff
#print axioms unjoined_conservation
#print axioms unjoined_full_traversal
#print axioms joined_count

end WheelGap
