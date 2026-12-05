import LeadingNorm
import DigitCriterion

namespace Erdos132.LeadingDigits

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2] [LinearOrder F]

/-- A separating residue expansion proves the logarithmic rare-distance
bound if its first unequal digit is recovered from the normalized norm.
The alphabet may have arbitrarily large cardinality. -/
theorem card_le (A : Finset Plane) (rho : R →+* F) (two_ne : (2:R) ≠ 0)
    (score : ℝ → R) (digit : Nat → Plane → F)
    (separates : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k, digit k x ≠ digit k y)
    (leading : ∀ x ∈ A, ∀ y ∈ A, ∀ k, (∀ i < k, digit i x = digit i y) →
      digit k x ≠ digit k y →
      LeadingNorm.HasLeading rho (score (dist x y)) k (digit k y - digit k x)) :
    A.card ≤ 2^(rareDistances A).card := by
  apply DigitCriterion.card_le A digit (fun d k t => LeadingNorm.HasLeading rho (score d) k t)
    (fun _ _ _ _ _ nx ny hx hy => LeadingNorm.unique rho two_ne nx ny hx hy) separates leading

end Erdos132.LeadingDigits

#print axioms Erdos132.LeadingDigits.card_le
