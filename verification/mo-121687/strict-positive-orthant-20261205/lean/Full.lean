import Accepted
import First
import Other
import Order

namespace MO121687Supplement

open MvPolynomial

noncomputable def polynomial (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  let x : Fin n → MvPolynomial (Fin n) ℚ :=
    fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
  (C (1 / (n : ℚ)) * ∑ k, x k ^ n) ^ (2 * n - 2) -
    ∏ k, C (1 / 2 : ℚ) * (x k ^ (2 * n - 2) + (∏ j ∈ Finset.univ.erase k, x j) ^ 2)

private theorem eval_polynomial {n : ℕ} (y : Fin n → ℝ) :
    (polynomial n).eval₂ (algebraMap ℚ ℝ) y = form (prefixSums y) := by
  classical
  change eval₂Hom (algebraMap ℚ ℝ) y (polynomial n) = _
  simp [polynomial, form, prefixSums, map_sub, map_mul, map_sum, map_prod, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']

/-- For every dimension in the original question, increasing any single input
strictly increases the value at every point of the positive real orthant. -/
theorem strict_coordinate {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hfix : ∀ i, i ≠ j → x i = y i) (hinc : x j < y j) :
    form (prefixSums x) < form (prefixSums y) := by
  obtain ⟨s, t, hoff, hsep⟩ : ∃ s t : Fin n → ℝ,
      (∀ i, i ≠ j → s i = t i) ∧ form (prefixSums s) ≠ form (prefixSums t) := by
    by_cases h : j.val = 0
    · exact separates_first hn j h
    · exact separates_other hn j h
  have hcoeff : ∀ d, 0 ≤ (polynomial n).coeff d := OMA.solution n hn
  simpa only [eval_polynomial] using
    strict_of_separates (polynomial n) j hcoeff hoff
      (by simpa only [eval_polynomial] using hsep) hx hfix hinc

end MO121687Supplement
