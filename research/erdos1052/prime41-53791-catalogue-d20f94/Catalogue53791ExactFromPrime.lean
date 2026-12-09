import Catalogue53791Physical
import Catalogue53791Witness
import Catalogue53791Sizes

namespace Erdos1052.Catalogue53791
open Erdos1052.Support53791.Catalogue

/-- The 305-entry catalogue is the largest support through one trillion under the original local law. -/
theorem exact_305_of_prime_table (prime : ∀ p ∈ candidates, NoProperDivisor p) :
    SuccessorLaw (fun p => p ∈ candidates) ∧ candidates.length = 305 ∧
    candidates.Nodup ∧ (∀ p ∈ candidates, p ≤ 10^12) ∧
    ∀ (P : Nat → Prop), SuccessorLaw P → ∀ p, P p → p ≤ 10^12 → p ∈ candidates := by
  refine ⟨(both_successor_witnesses_of_prime prime).1, retained_counts.1, catalogue_sizes_and_bounds.1,
    catalogue_sizes_and_bounds.2.2.1, ?_⟩
  intro P law p hp hbound
  have same : primes = candidates := by decide +kernel
  exact same ▸ covers law p hp hbound

/-- The catalogue with 41983 absent and 53791 present is sharp for the original
local successor law. The universal conclusion applies to every prime below the cutoff. -/
theorem exact_290_of_prime_table (prime : ∀ p ∈ candidates, NoProperDivisor p) :
    SuccessorLaw (fun p => p ∈ kept) ∧ kept.length = 290 ∧ kept.Nodup ∧
    (∀ p ∈ kept, p ≤ 10^12) ∧ 53791 ∈ kept ∧ 41983 ∉ kept ∧
    ∀ (P : Nat → Prop), SuccessorLaw P → (¬ P 41983) → ∀ p, P p → p ≤ 10^12 → p ∈ kept :=
  ⟨(both_successor_witnesses_of_prime prime).2, retained_counts.2.2.1, catalogue_sizes_and_bounds.2.1,
    catalogue_sizes_and_bounds.2.2.2, retained_counts.2.2.2.1,
    retained_counts.2.2.2.2, fun _ law missing p hp bound =>
      catalogue_290_of_successor_law law missing p hp bound⟩


#print axioms exact_305_of_prime_table
#print axioms exact_290_of_prime_table
end Erdos1052.Catalogue53791
