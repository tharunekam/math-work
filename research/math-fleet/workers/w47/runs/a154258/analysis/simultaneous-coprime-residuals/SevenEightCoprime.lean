import Small7
import Small8
import Catalog7Parity0
import Catalog7Parity1
import Catalog8Parity0
import Catalog8Parity1

set_option autoImplicit false
namespace A154258.ResidueCertificate

theorem seven_coprime_candidates (n : Nat) (large : 69 ≤ n) :
    CandidateConclusion 7 1211 n := by
  by_cases small : n < 1214
  · exact Small7.conclusion n large small
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · exact Catalog7Parity0.conclusion n (by omega) even
  · exact candidateConclusion_mono (by decide : 818 ≤ 1211)
      (Catalog7Parity1.conclusion n (by omega) odd)

theorem eight_coprime_candidates (n : Nat) (large : 92 ≤ n) :
    CandidateConclusion 8 2038 n := by
  by_cases small : n < 2041
  · exact Small8.conclusion n large small
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · exact candidateConclusion_mono (by decide : 1389 ≤ 2038)
      (Catalog8Parity0.conclusion n (by omega) even)
  · exact Catalog8Parity1.conclusion n (by omega) odd

#print axioms seven_coprime_candidates
#print axioms eight_coprime_candidates
end A154258.ResidueCertificate
