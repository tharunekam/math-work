import TerminalFixedPoints

/-!
# First iteration reaching a terminal value of the A247824 map

This trace uses the exact rank equalities already present in the three accepted
trajectory sources. The numerical check records the argument, the strictly
increasing transition, and the cap at each step.
-/

namespace W854.FirstVisit

open W854.ExactTerminal

def Exact : List (ℕ × ℕ) → Prop
  | [] => True
  | (z, r) :: rest => Nat.primeCounting' z = r ∧ Exact rest

def shape (k a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, r) :: rest =>
    decide (z = k * (a + 1322164) - 20868473 ∧ a < r + 1 ∧ r + 1 ≤ 1748116320732) &&
      shape k (r + 1) rest

def lastRank (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => a
  | (_, r) :: rest => lastRank (r + 1) rest

theorem follow {k a : ℕ} {rows : List (ℕ × ℕ)} (ranks : Exact rows)
    (checked : shape k a rows = true) :
    a ≤ lastRank a rows ∧
      (step k)^[rows.length] a = lastRank a rows ∧
      ∀ j, j < rows.length → (step k)^[j] a < lastRank a rows := by
  induction rows generalizing a with
  | nil =>
    exact ⟨le_rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | cons row rest ih =>
    obtain ⟨z, r⟩ := row
    obtain ⟨rank, tailRanks⟩ := ranks
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨argument, strict, cap⟩, tailShape⟩ := checked
    have transition : step k a = r + 1 := by
      unfold step
      rw [← argument, rank, min_eq_right cap, max_eq_right strict.le]
    obtain ⟨lower, terminal, before⟩ := ih (a := r + 1) tailRanks tailShape
    refine ⟨strict.le.trans lower, ?_, ?_⟩
    · change (step k)^[rest.length + 1] a = lastRank (r + 1) rest
      rw [Function.iterate_succ_apply, transition]
      exact terminal
    · intro j hj
      cases j with
      | zero => exact strict.trans_le lower
      | succ j =>
        change (step k)^[j + 1] a < lastRank (r + 1) rest
        rw [Function.iterate_succ_apply, transition]
        exact before j (Nat.lt_of_succ_lt_succ hj)

theorem first {k a : ℕ} {rows : List (ℕ × ℕ)} (ranks : Exact rows)
    (checked : shape k a rows = true) :
    IsLeast {j : ℕ | (step k)^[j] a = lastRank a rows} rows.length := by
  obtain ⟨_, terminal, before⟩ := follow ranks checked
  refine ⟨terminal, ?_⟩
  intro j equality
  by_contra! smaller
  exact (before j smaller).ne equality

theorem monotone_slope (a : ℕ) : Monotone (fun k => step k a) := by
  intro k l h
  apply max_le_max le_rfl
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (a + 1322164) h) 20868473))

theorem compare_iterations {k l : ℕ} (h : k ≤ l) (j a : ℕ) :
    (step k)^[j] a ≤ (step l)^[j] a := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (step_mono k ih).trans (monotone_slope _ h)

end W854.FirstVisit

#print axioms W854.FirstVisit.first
#print axioms W854.FirstVisit.compare_iterations
