import CatalogueFactorialCriterion
import CatalogueFactorialNumbers
import Catalogue53791Exclusion
import Repeated41TailRows

namespace Erdos1052.Catalogue53791.Factorial
open Erdos1052.Support53791.Catalogue
open Repeated41TailRows

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def small : List Nat := candidates.take 24
private def large : List Nat := candidates.drop 24

private theorem small_checked : small.all trialPrime = true := by decide +kernel

private theorem list_product : large.prod = modulus := by decide +kernel

private theorem bounded : large.all (fun p => decide (p < (974060+1)*(974060+1))) = true := by
  decide +kernel

private theorem residue_coprime : Nat.gcd residue modulus = 1 := by decide +kernel

/-- After the trial checks, the only remaining arithmetic input is one explicit factorial residue. -/
theorem candidates_noProperDivisor_of_one_residue
    (h : fac 974060 % modulus = residue) :
    ∀ p ∈ candidates, NoProperDivisor p := by
  have hprime : ∀ p ∈ large, NoProperDivisor p := by
    apply list_noProperDivisor_of_factorial_residue (B := 974060) (R := residue)
    · intro p hp
      exact of_decide_eq_true ((List.all_eq_true.mp bounded) p hp)
    · rw [list_product]
      exact h
    · rw [list_product]
      exact residue_coprime
  intro p hp
  have split : candidates = small ++ large := (List.take_append_drop 24 candidates).symm
  rw [split, List.mem_append] at hp
  rcases hp with hs | hl
  · have hp' := trialPrime_sound ((List.all_eq_true.mp small_checked) p hs)
    intro d hd hdp div
    rcases hp'.2 d div with h1 | h2 <;> omega
  · exact hprime p hl

#print axioms candidates_noProperDivisor_of_one_residue

end Erdos1052.Catalogue53791.Factorial
