import Catalogue53791Physical
import Catalogue53791Witness
import Catalogue53791Primes

namespace Erdos1052.Catalogue53791
open Erdos1052.Support53791.Catalogue

/-- Both largest local supports themselves satisfy every clause of SuccessorLaw. -/
theorem both_successor_witnesses :
    SuccessorLaw (fun p => p ∈ candidates) ∧ SuccessorLaw (fun p => p ∈ kept) :=
  both_successor_witnesses_of_prime candidates_noProperDivisor

/-- The catalogue with 41983 absent and 53791 present is sharp for the original
local successor law. The universal conclusion applies to every prime below the cutoff. -/
theorem exact_290_for_successor_law :
    SuccessorLaw (fun p => p ∈ kept) ∧ kept.length = 290 ∧ 53791 ∈ kept ∧ 41983 ∉ kept ∧
    ∀ (P : Nat → Prop), SuccessorLaw P → (¬ P 41983) → ∀ p, P p → p ≤ 10^12 → p ∈ kept :=
  ⟨both_successor_witnesses.2, retained_counts.2.2.1, retained_counts.2.2.2.1,
    retained_counts.2.2.2.2, fun _ law missing p hp bound =>
      catalogue_290_of_successor_law law missing p hp bound⟩

#print axioms both_successor_witnesses
#print axioms exact_290_for_successor_law
end Erdos1052.Catalogue53791
