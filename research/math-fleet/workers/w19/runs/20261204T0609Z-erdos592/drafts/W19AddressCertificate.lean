import W19PatternAutomaton

/-! An addressable finite witness table: evaluating one transition reads
only two rows. Checking small blocks avoids expanding an entire concatenated
array in the kernel for each individual lookup. -/
namespace W19PatternAutomaton

def indexRowOK (q n bad : Nat) (step : Transition) (row : Nat → Row) (i : Nat) : Bool :=
  decide ((row i).1 ≠ bad) && (List.range q).all (fun a =>
    match step (row i).1 a with
    | none => true
    | some t =>
      let j := (row i).2[a]?.getD n
      decide (j < n ∧ (row j).1 = t))

theorem drive_safe_indexed {q n bad : Nat} {step : Transition} {row : Nat → Row}
    (hv : ∀ i < n, indexRowOK q n bad step row i = true) {i : Nat} (hi : i < n)
    (w : List Nat) (hw : ∀ a ∈ w, a < q) : drive step (row i).1 w ≠ some bad := by
  induction w generalizing i with
  | nil =>
    intro he
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (hv i hi)).1) (Option.some.inj he)
  | cons a w ih =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hv i hi)).2 a
      (List.mem_range.mpr (hw a (.head _)))
    rcases hg : step (row i).1 a with _ | t
    · simp [drive,hg]
    · rw [hg] at h
      have hh := of_decide_eq_true h
      simpa only [drive,hg,Option.bind_some,← hh.2] using
        ih hh.1 (fun p hp => hw p (.tail _ hp))

end W19PatternAutomaton
