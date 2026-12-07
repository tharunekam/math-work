import Mathlib

namespace E138Regularity.Cubic

open Finset
open scoped BigOperators

/-- Truncating short integer runs preserves sufficient positive discrepancy
among the remaining long cells, even though those cells need no longer cover
the host with exact multiplicity. -/
theorem cell_after_truncation {ι : Type*} [Fintype ι] [Nonempty ι]
    (D len : ι → ℝ) (η total : ℝ) (hη : 0 < η) (hl : ∀ i, 0 < len i)
    (size : ∑ i, len i ≤ total)
    (absolute : η * total / 2 ≤ ∑ i, |D i|)
    (signed : -(η * total / 4) ≤ ∑ i, D i) :
    ∃ i, (η/8) * len i ≤ D i := by
  classical
  have lengthCost := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ η/4)
  have choose : (∑ i, 2*((η/8)*len i)) ≤ ∑ i, (|D i|+D i) := by
    rw [← mul_sum, ← mul_sum, sum_add_distrib]
    linarith
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset ι).Nonempty) choose
  refine ⟨i,?_⟩
  by_cases pos : 0 ≤ D i
  · rw [abs_of_nonneg pos] at hi
    linarith
  · have h := mul_pos (show 0 < η/8 by positivity) (hl i)
    rw [abs_of_neg (lt_of_not_ge pos)] at hi
    linarith

/-- Raw interval loss, lost signed mass, and phase-freezing error give exactly
the two scalar hypotheses of the retention lemma. -/
theorem discard_and_freeze {total η corr shortAbs shortSigned error longAbs longSigned : ℝ}
    (η0 : 0 ≤ η) (total0 : 0 ≤ total) (initial : η*total ≤ corr)
    (shortBound : shortAbs ≤ η*total/4) (signedBound : |shortSigned| ≤ shortAbs)
    (cancel : longSigned + shortSigned = 0) (freezeError : error ≤ η*total/8)
    (measured : corr ≤ shortAbs + error + longAbs) :
    η*total/2 ≤ longAbs ∧ -(η*total/4) ≤ longSigned := by
  constructor
  · linarith [mul_nonneg η0 total0]
  · linarith [le_abs_self shortSigned]

end E138Regularity.Cubic
