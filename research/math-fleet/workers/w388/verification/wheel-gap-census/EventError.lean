prelude
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Nat.Sum

namespace WheelClosureLaw

/-- A run of deleted vertices bounded by two surviving vertices. The consecutive
    component widths are left, then inside, then right. -/
structure Run where
  left : Nat
  inside : List Nat
  right : Nat

private def adjacent (left : Nat) (inside : List Nat) (right : Nat) : List Nat :=
  match inside with
  | [] => [left + right]
  | x :: xs => (left + x) :: adjacent x xs right

private theorem adjacent_length (left : Nat) (inside : List Nat) (right : Nat) :
    (adjacent left inside right).length = inside.length + 1 := by
  induction inside generalizing left with
  | nil => rfl
  | cons x xs ih => simp [adjacent, ih]

/-- Count each selected edge among the genuinely merged gaps. -/
def actualHits (keep : Nat → Bool) (run : Run) : Nat :=
  if keep (run.left + run.inside.sum + run.right) then 1 else 0

/-- The signed number obtained by replacing every pair around a deleted vertex
    separately. Each interior component then has to be removed once. -/
def separateHits (keep : Nat → Bool) (run : Run) : Int :=
  ((adjacent run.left run.inside run.right).countP keep : Int) -
  (run.inside.countP keep : Int)

/-- The two counts agree exactly for one isolated deletion. -/
theorem singleton_exact (keep : Nat → Bool) (left right : Nat) :
    separateHits keep ⟨left, [], right⟩ = actualHits keep ⟨left, [], right⟩ := by
  cases h : keep (left + right) <;> simp [separateHits, actualHits, adjacent, h]

private def runBudget (run : Run) : Nat :=
  if run.inside.isEmpty then 0 else run.inside.length + 1

/-- A run with ℓ deletions changes an arbitrary indicator count by at most ℓ.
    If ℓ=1 the change is zero. -/
theorem run_error (keep : Nat → Bool) (run : Run) :
    -(runBudget run : Int) ≤ (actualHits keep run : Int) - separateHits keep run ∧
    (actualHits keep run : Int) - separateHits keep run ≤ (runBudget run : Int) := by
  rcases run with ⟨left, inside, right⟩
  cases inside with
  | nil =>
    simp [singleton_exact, runBudget]
  | cons x xs =>
    have one : actualHits keep ⟨left, x :: xs, right⟩ ≤ 1 := by
      simp only [actualHits]
      split <;> omega
    have inner := List.countP_le_length (p := keep) (l := x :: xs)
    have outer := List.countP_le_length (p := keep) (l := adjacent left (x :: xs) right)
    rw [adjacent_length] at outer
    simp only [separateHits, runBudget, List.isEmpty_cons, Bool.false_eq_true, if_false]
    omega

def budget : List Run → Nat
  | [] => 0
  | run :: runs => runBudget run + budget runs

/-- This counts adjacent old vertices deleted together: a run of ℓ deletions
    contributes exactly ℓ−1 such pairs. -/
def deletedPairs : List Run → Nat
  | [] => 0
  | run :: runs => run.inside.length + deletedPairs runs

def multiRuns : List Run → Nat
  | [] => 0
  | run :: runs => (if run.inside.isEmpty then 0 else 1) + multiRuns runs

theorem exact_budget (runs : List Run) :
    budget runs = deletedPairs runs + multiRuns runs := by
  induction runs with
  | nil => rfl
  | cons run runs ih =>
    rcases run with ⟨left, inside, right⟩
    cases inside <;> simp [budget, deletedPairs, multiRuns, runBudget, ih] <;> omega

theorem multiRuns_le_deletedPairs (runs : List Run) : multiRuns runs ≤ deletedPairs runs := by
  induction runs with
  | nil => decide
  | cons run runs ih =>
    rcases run with ⟨left, inside, right⟩
    cases inside <;> simp [deletedPairs, multiRuns] <;> omega

/-- A fixed common contribution cancels when the entire gap counts are compared. -/
def difference (keep : Nat → Bool) : List Run → Int
  | [] => 0
  | run :: runs => (actualHits keep run : Int) - separateHits keep run + difference keep runs

theorem summed_error (keep : Nat → Bool) (runs : List Run) :
    -((budget runs : Int)) ≤ difference keep runs ∧
    difference keep runs ≤ (budget runs : Int) := by
  induction runs with
  | nil => simp [difference, budget]
  | cons run runs ih =>
    have single := run_error keep run
    simp only [difference, budget, Int.natCast_add]
    omega

/-- Uniformly over all selected gap lengths, the unnormalized count discrepancy
    is at most twice the number of consecutive pairs deleted together. -/
theorem uniform_event_error (keep : Nat → Bool) (runs : List Run) :
    -(2 * (deletedPairs runs : Int)) ≤ difference keep runs ∧
    difference keep runs ≤ 2 * (deletedPairs runs : Int) := by
  have both := summed_error keep runs
  rw [exact_budget, Int.natCast_add] at both
  have count := multiRuns_le_deletedPairs runs
  omega

def actualTotal (keep : Nat → Bool) : List Run → Nat
  | [] => 0
  | run :: runs => actualHits keep run + actualTotal keep runs

def separateTotal (keep : Nat → Bool) : List Run → Int
  | [] => 0
  | run :: runs => separateHits keep run + separateTotal keep runs

theorem difference_eq (keep : Nat → Bool) (runs : List Run) :
    difference keep runs = (actualTotal keep runs : Int) - separateTotal keep runs := by
  induction runs with
  | nil => rfl
  | cons run runs ih =>
    simp only [actualTotal, separateTotal, difference, ih, Int.natCast_add]
    omega

/-- Every untouched gap makes the same contribution to both sides. The bound
    remains valid for the complete event counts after adding this common part. -/
theorem whole_event_error (keep : Nat → Bool) (runs : List Run) (untouched : Nat) :
    let actual : Int := ↑(untouched + actualTotal keep runs)
    let separate : Int := (untouched : Int) + separateTotal keep runs
    (-(2 * (deletedPairs runs : Int)) ≤ actual - separate ∧
      actual - separate ≤ 2 * (deletedPairs runs : Int)) := by
  have h := uniform_event_error keep runs
  rw [difference_eq] at h
  simp only [Int.natCast_add]
  omega

#print axioms difference_eq
#print axioms whole_event_error
#print axioms singleton_exact
#print axioms run_error
#print axioms exact_budget
#print axioms multiRuns_le_deletedPairs
#print axioms summed_error
#print axioms uniform_event_error

end WheelClosureLaw
