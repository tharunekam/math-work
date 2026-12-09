import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace A059958Record

open Finset
open OMA.S_oeis_a059958

def witness : ℕ := 567969628457303709

def leftFactors : Finset ℕ := {3,7,13,17,23,31,73,79,139,277,773}
def rightFactors : Finset ℕ := {2,5,11,19,29,41,43,53,59,71,89,269}

private theorem factors {n : ℕ} (S : Finset ℕ)
    (prime : S.filter (fun p => 2 ≤ p ∧ p.minFac = p) = S)
    (value : (∏ p ∈ S, p) = n) : n.primeFactors = S := by
  rw [← value]
  exact Nat.primeFactors_prod (Record23.prime_of_minFac_filter S prime)

theorem left_prime_factors : witness.primeFactors = leftFactors :=
  factors _ (by decide +kernel) (by decide +kernel)

theorem right_prime_factors : (witness+1).primeFactors = rightFactors :=
  factors _ (by decide +kernel) (by decide +kernel)

theorem witness_factor_count : (witness*(witness+1)).primeFactors.card = 23 := by
  have hleft : witness ≠ 0 := by decide
  have hright : witness+1 ≠ 0 := by omega
  rw [Nat.primeFactors_mul hleft hright, left_prime_factors, right_prime_factors]
  decide +kernel

theorem maximum_through_witness
    (search : OMA.R_oeis_a059958_R1_H2_R1.H2) :
    (∀ m : ℕ, 1 ≤ m → m ≤ witness → (m*(m+1)).primeFactors.card ≤ 23) ∧
      (witness*(witness+1)).primeFactors.card = 23 := by
  refine ⟨?_, witness_factor_count⟩
  intro m hm hu
  exact Nat.le_of_lt_succ (RecordSearch.no_level24_of_reject search m hm hu)

theorem all_higher_thresholds_exceed_witness
    (search : OMA.R_oeis_a059958_R1_H2_R1.H2) (n : ℕ) (hn : 24 ≤ n) :
    witness < a n := by
  obtain ⟨hpos, hge⟩ := Record23.least_spec n
  by_contra! bound
  have cap := RecordSearch.no_level24_of_reject search (a n) hpos bound
  change (a n * (a n+1)).primeFactors.card < 24 at cap
  change n ≤ (a n * (a n+1)).primeFactors.card at hge
  omega

theorem wilson_at_twenty_three (search : OMA.R_oeis_a059958_R1_H2_R1.H2) :
    a 23 = base 23 - 1 := Record23.agree_at_23 search

#print axioms left_prime_factors
#print axioms right_prime_factors
#print axioms witness_factor_count
#print axioms maximum_through_witness
#print axioms all_higher_thresholds_exceed_witness
#print axioms wilson_at_twenty_three

end A059958Record
