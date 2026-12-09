import Catalogue53791ExactFromPrime
import CatalogueFactorialPrimes

namespace Erdos1052.Catalogue53791
open Erdos1052.Support53791.Catalogue

/-- Both largest local supports themselves satisfy every clause of SuccessorLaw. -/
theorem both_successor_witnesses :
    SuccessorLaw (fun p => p ∈ candidates) ∧ SuccessorLaw (fun p => p ∈ kept) :=
  both_successor_witnesses_of_prime Factorial.all_305_noProperDivisor

/-- The 305-entry catalogue is the largest support through one trillion under the original local law. -/
theorem exact_305_for_successor_law :
    SuccessorLaw (fun p => p ∈ candidates) ∧ candidates.length = 305 ∧
    candidates.Nodup ∧ (∀ p ∈ candidates, p ≤ 10^12) ∧
    ∀ (P : Nat → Prop), SuccessorLaw P → ∀ p, P p → p ≤ 10^12 → p ∈ candidates :=
  exact_305_of_prime_table Factorial.all_305_noProperDivisor

/-- The catalogue with 41983 absent and 53791 present is sharp for the original
local successor law. The universal conclusion applies to every prime below the cutoff. -/
theorem exact_290_for_successor_law :
    SuccessorLaw (fun p => p ∈ kept) ∧ kept.length = 290 ∧ kept.Nodup ∧
    (∀ p ∈ kept, p ≤ 10^12) ∧ 53791 ∈ kept ∧ 41983 ∉ kept ∧
    ∀ (P : Nat → Prop), SuccessorLaw P → (¬ P 41983) → ∀ p, P p → p ≤ 10^12 → p ∈ kept :=
  exact_290_of_prime_table Factorial.all_305_noProperDivisor

#print axioms both_successor_witnesses
#print axioms exact_305_for_successor_law
#print axioms exact_290_for_successor_law
end Erdos1052.Catalogue53791
