import Mathlib

open scoped BigOperators

namespace W57.TerminalSpatial

/-- Explicit lower radius from the existing support budget. -/
theorem inner_radius (D s : ℝ) (hs : 40 ≤ s) (hD : D = s^2) :
    D/3 ≤ D/2 - 1 - 6*s := by
  rw [hD]
  have hs0 : 0 ≤ s := by linarith
  have ht : 0 ≤ (s-40)*s := mul_nonneg (by linarith) hs0
  nlinarith only [ht,hs]

/-- Finite polar angular density coefficient, before division by the
positive inner radius. -/
theorem radial_coefficient (D s : ℝ) (hs : 40 ≤ s) (hD : D = s^2) :
    (D/2+6*s)^2 ≤ (D/2+30*s)*(D/2-1-6*s) := by
  rw [hD]
  have hs0 : 0 ≤ s := by linarith
  have ht : 0 ≤ (s-40)*s := mul_nonneg (by linarith) hs0
  have hu : 0 ≤ (s-40)*s^2 := mul_nonneg (by linarith) (sq_nonneg s)
  nlinarith only [ht,hu,hs0]

/-- Aggregate disk-content lower bound from the geometric local capacities. -/
theorem cover_content {ι : Type*} (I : Finset ι) (r N : ι → ℝ)
    (E q c : ℝ) (hc : 0 < c)
    (hcover : E-q ≤ ∑ i ∈ I, N i)
    (hlocal : ∀ i ∈ I, N i ≤ c*r i) :
    (E-q)/c ≤ ∑ i ∈ I, r i := by
  apply (div_le_iff₀ hc).mpr
  calc
    E-q ≤ ∑ i ∈ I, N i := hcover
    _ ≤ ∑ i ∈ I, c*r i := Finset.sum_le_sum hlocal
    _ = (∑ i ∈ I, r i)*c := by rw [mul_comm (∑ i ∈ I, r i) c, Finset.mul_sum]

/-- Finite angular budget, conditional on the established original terminal
count and the geometric bound for the exceptional sites. -/
theorem angular_budget (D g q j c a : ℝ)
    (hT : D ≤ g+q+j+c*a) (_hgj : g+q+j < D) (hc : 0 < c) :
    (D-g-q-j)/c ≤ a := by
  apply (div_le_iff₀ hc).mpr
  nlinarith only [hT]

#print axioms inner_radius
#print axioms radial_coefficient
#print axioms cover_content
#print axioms angular_budget

end W57.TerminalSpatial
