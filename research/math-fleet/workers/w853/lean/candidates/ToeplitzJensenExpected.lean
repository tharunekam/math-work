import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open OMA.S_oeis_a085807

/-- Independent goal: compare the two registered integer permanents whenever
the normalized natural mean of the log likelihood ratio is nonnegative. -/
def W853Expected : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), f 0 = 0 →
    Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (let weight (g : ℕ → ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
       ∏ j : Fin n, ((toeplitzMatrix n g j (π j) : ℤ) : ℝ)
     0 ≤ ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ j, π j ≠ j)),
       (weight id π / (a n : ℝ)) * Real.log (weight f π / weight id π)) →
    a n ≤ matrixPerm (toeplitzMatrix n f)
