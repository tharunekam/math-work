import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos552

/-- Incidence moment bound for p disjoint private leave pairs of common
degree D. The sites are vertices outside the 2p endpoints. The first
moment counts incidences with the pair neighborhoods, and the second
counts ordered incidences using the four witnesses for two distinct pairs. -/
theorem private_pair_cap_of_incidence_moments {ι : Type*} (sites : Finset ι)
    (weight : ι → ℝ) (N D p : ℝ) (hp : 0 < p)
    (hcard : (sites.card : ℝ) = N - 2 * p)
    (hfirst : ∑ i ∈ sites, weight i = 2 * (D - 1) * p)
    (hsecond : ∑ i ∈ sites, weight i ^ 2 = 2 * (D - 1) * p + 4 * p * (p - 1)) :
    4 * p ^ 2 ≤ N * (D - 3) + 2 * p * (N - D ^ 2 + D + 2) := by
  have hcs : (∑ i ∈ sites, weight i) ^ 2 ≤
      (sites.card : ℝ) * ∑ i ∈ sites, weight i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq sites (fun _ => (1 : ℝ)) weight
  rw [hcard, hfirst, hsecond] at hcs
  have hprod : 0 ≤ (2 * p) * (N * (D - 3) +
      2 * p * (N - D ^ 2 + D + 2) - 4 * p ^ 2) := by
    nlinarith only [hcs]
  have hpos : 0 < 2 * p := by linarith
  have hdiff := (mul_nonneg_iff_of_pos_left hpos).mp hprod
  linarith only [hdiff]

/-- Eliminate the unknown pair count from the bound at shifted order
N=q²+q+1−t when incidences give the lower bound U≤2p. -/
theorem shifted_profile_bound_of_private_pair_cap (N q t U p : ℝ)
    (hN : N = q ^ 2 + q + 1 - t) (ht : 2 ≤ t) (hU : 2 ≤ U) (hp : U ≤ 2 * p)
    (hcap : 4 * p ^ 2 ≤ N * ((q + 1) - 3) +
      2 * p * (N - (q + 1) ^ 2 + (q + 1) + 2)) :
    U ^ 2 + (t - 3) * U ≤ (q - 2) * N := by
  have hcap' : 4 * p ^ 2 + 2 * (t - 3) * p ≤ (q - 2) * N := by
    rw [hN] at hcap ⊢
    nlinarith only [hcap]
  have hdiff : 0 ≤ 2 * p - U := by linarith
  have hsum : 0 ≤ 2 * p + U + t - 3 := by linarith
  nlinarith only [hcap', mul_nonneg hdiff hsum]

end Erdos552

#print axioms Erdos552.private_pair_cap_of_incidence_moments
#print axioms Erdos552.shifted_profile_bound_of_private_pair_cap
