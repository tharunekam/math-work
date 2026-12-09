import Mathlib

/-!
The median question in OEIS A071324, posed by Shreyansh Jaiswal.
This file specifies the mathematical target. No proof of the target is declared.
-/

namespace A071324

/-- Subtract the alternating sum of the remaining list from the current divisor. -/
def alternatingDivisors : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) - alternatingDivisors ds

/-- The divisors are in decreasing order, with the largest given positive sign. -/
def chi (n : ℕ) : ℤ :=
  alternatingDivisors (n.divisors.sort (fun x y : ℕ => x ≥ y))

/-- The fraction of positive integers through N whose normalized value is above c. -/
noncomputable def frequencyAbove (c : ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun n : ℕ => c < (chi n : ℝ) / (n : ℝ))).card : ℝ) /
    (N : ℝ)

/-- The qualitative existence question. A proof would be a term of this proposition. -/
def MedianConjecture : Prop :=
  ∃ c : ℝ, Filter.Tendsto (frequencyAbove c) Filter.atTop (nhds ((1 : ℝ) / 2))

end A071324
