import Mathlib

open scoped BigOperators

namespace Erdos552

/-- The actual finite-slot Cauchy step, retaining ordered pair incidences. -/
theorem srg_triangle_slot_capacity {ι : Type*} (sites : Finset ι)
    (w : ι → ℝ) (S B H M T F : ℝ)
    (hcard : (sites.card : ℝ) = S - B)
    (hfirst : (∑ i ∈ sites, w i) = H)
    (hpair : (∑ i ∈ sites, w i * (w i - 1)) ≤ M * T + F) :
    H^2 ≤ (S - B) * (H + M * T + F) := by
  have hcs : (∑ i ∈ sites, w i)^2 ≤
      (sites.card : ℝ) * ∑ i ∈ sites, w i^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq sites (fun _ => (1 : ℝ)) w
  have hsplit : (∑ i ∈ sites, w i^2) =
      (∑ i ∈ sites, w i) + (∑ i ∈ sites, w i * (w i - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hbound : (∑ i ∈ sites, w i^2) ≤ H + M * T + F := by
    rw [hsplit, hfirst]
    linarith
  rw [hfirst, hcard] at hcs
  have hn : 0 ≤ S - B := by
    rw [← hcard]
    positivity
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound hn)

/-- For an exact template the local slot budget cancels one positive factor
of the triangle-free degree. -/
theorem srg_triangle_local_exact {ι : Type*} (sites : Finset ι)
    (w : ι → ℝ) (k b lam M : ℝ)
    (hb : 0 < b)
    (hcard : (sites.card : ℝ) = k - b)
    (hfirst : (∑ i ∈ sites, w i) = lam * b)
    (hpair : (∑ i ∈ sites, w i * (w i - 1)) ≤ M * b * (b - 1)) :
    lam^2 * b ≤ (k - b) * (lam + M * (b - 1)) := by
  have hpair' : (∑ i ∈ sites, w i * (w i - 1)) ≤
      M * (b * (b - 1)) + 0 := by nlinarith only [hpair]
  have h := srg_triangle_slot_capacity sites w k b (lam * b)
    M (b * (b - 1)) 0 hcard hfirst hpair'
  have hp : 0 ≤ b * ((k - b) * (lam + M * (b - 1)) - lam^2 * b) := by
    nlinarith only [h]
  have hdiff := (mul_nonneg_iff_of_pos_left hb).mp hp
  linarith

end Erdos552

#print axioms Erdos552.srg_triangle_slot_capacity
#print axioms Erdos552.srg_triangle_local_exact
