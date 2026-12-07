import Mathlib

open Finset

namespace Erdos25Hazard

/-- A finite conditional first-hit identity at every stage gives an unconditional
bound on the total predictable weight of the final survivors. The entries of
`hazard` include the point mass of the corresponding finite probability space. -/
theorem survivor_hazard {α ι : Type*} [DecidableEq α]
    (stages : Finset ι) (survivors : Finset α) (before : ι → Finset α)
    (hazard : ι → α → ℝ) (hitMass : ι → ℝ)
    (nested : ∀ i ∈ stages, survivors ⊆ before i)
    (nonneg : ∀ i x, 0 ≤ hazard i x)
    (firstHit : ∀ i ∈ stages, ∑ x ∈ before i, hazard i x = hitMass i) :
    ∑ x ∈ survivors, ∑ i ∈ stages, hazard i x ≤ ∑ i ∈ stages, hitMass i := by
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← firstHit i hi]
  exact sum_le_sum_of_subset_of_nonneg (nested i hi) fun x _ _ => nonneg i x

/-- Among survivors, the probability with tail hazard at least h is bounded
by the remaining first-hit probability divided by h. No independence assumption
enters after the conditional identities have been obtained. -/
theorem high_survivor_mass {α ι : Type*} [DecidableEq α]
    (stages : Finset ι) (survivors high : Finset α) (before : ι → Finset α)
    (hazard : ι → α → ℝ) (hitMass : ι → ℝ) (mass : α → ℝ) (h : ℝ)
    (included : high ⊆ survivors) (nested : ∀ i ∈ stages, survivors ⊆ before i)
    (nonneg : ∀ i x, 0 ≤ hazard i x)
    (firstHit : ∀ i ∈ stages, ∑ x ∈ before i, hazard i x = hitMass i)
    (large : ∀ x ∈ high, h * mass x ≤ ∑ i ∈ stages, hazard i x) :
    h * (∑ x ∈ high, mass x) ≤ ∑ i ∈ stages, hitMass i := by
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ high, ∑ i ∈ stages, hazard i x := sum_le_sum large
    _ ≤ ∑ x ∈ survivors, ∑ i ∈ stages, hazard i x :=
      sum_le_sum_of_subset_of_nonneg included fun x _ _ => sum_nonneg fun i _ => nonneg i x
    _ ≤ _ := survivor_hazard stages survivors before hazard hitMass nested nonneg firstHit

#print axioms survivor_hazard
#print axioms high_survivor_mass

end Erdos25Hazard
