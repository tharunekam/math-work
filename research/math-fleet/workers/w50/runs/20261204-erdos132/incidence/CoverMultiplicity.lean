import TwoLengthCover
import OMAStatements.S_erdos_132

namespace Erdos132.TwoLengthCover
open Erdos132.CircleIncidence (Plane)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- If both realized distances are frequent, a common vertex cover must be large. -/
theorem two_frequent_cover (A T : Finset Plane) {r s : ℝ} (hrs : r ≠ s)
    (fr : A.card < pairMultiplicity A r) (fs : A.card < pairMultiplicity A s)
    (cover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (dist x y = r ∨ dist x y = s) → x ∈ T ∨ y ∈ T) :
    2*A.card + 2 ≤ A.card + 2 * (2*T.card).choose 2 := by
  have h := ordered_pair_budget A T hrs cover
  change A.card < (orderedPairs A r).card / 2 at fr
  change A.card < (orderedPairs A s).card / 2 at fs
  omega

/-- Squaring the common-cover lower bound avoids rounding square roots. -/
theorem two_frequent_cover_sq (A T : Finset Plane) {r s : ℝ} (hrs : r ≠ s)
    (fr : A.card < pairMultiplicity A r) (fs : A.card < pairMultiplicity A s)
    (cover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (dist x y = r ∨ dist x y = s) → x ∈ T ∨ y ∈ T) :
    A.card + 2 ≤ (2 * T.card)^2 := by
  have h := two_frequent_cover A T hrs fr fs cover
  let k := 2 * T.card
  have hh : 2 * k.choose 2 ≤ k^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le _ _))
  change 2*A.card + 2 ≤ A.card + 2*k.choose 2 at h
  change A.card + 2 ≤ k^2
  omega

end Erdos132.TwoLengthCover

#print axioms Erdos132.TwoLengthCover.two_frequent_cover

#print axioms Erdos132.TwoLengthCover.two_frequent_cover_sq
