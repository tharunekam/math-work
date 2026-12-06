import DyadicWheel
import BlockMoments

/-! Uniform two-weight and survival-density estimates on the dyadic prime blocks. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

/-- A truncated dyadic block has bounded inflation, positive density, and a
uniform exponentially small omitted elementary symmetric sum at every order. -/
theorem dyadic_block_estimates (x a : ℕ) (positive : 0 < a) :
    let P := (tail (2^a) (2^(2*a))).filter (fun p => p ≤ x)
    (∏ p ∈ P, (1 + 2*(p : ℝ)⁻¹)) ≤ 81 ∧
      1/81 ≤ (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ∧ ∀ s : ℕ,
        (2 : ℝ)^s * (∑ T ∈ P.powersetCard s, ∏ p ∈ T, (p : ℝ)⁻¹) ≤ 81 := by
  classical
  let P := (tail (2^a) (2^(2*a))).filter (fun p => p ≤ x)
  have local_mass : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 2 := by
    calc
      _ ≤ mass (2^a) (2^(2*a)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 := doubling_shell_mass a positive
  apply block_weight_bounds P (fun p : ℕ => (p : ℝ)⁻¹) (fun p => by positivity) _ local_mass
  intro p member
  have prime := prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp member).1).1
  have low : (2 : ℝ) ≤ p := by exact_mod_cast prime.two_le
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) low

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.dyadic_block_estimates
