module

prelude
public import CoreSmall7
public import CoreCatalog7Parity0
public import CoreCatalog7Parity1

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open A154258.ResidueCertificate

theorem seven_coprime_candidates (n : Nat) (large : 69 ≤ n) :
    CandidateConclusion 7 1211 n := by
  rcases Classical.em (n < 1214) with small | small
  · exact Small7.conclusion n large small
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · exact Catalog7Parity0.Arithmetic.conclusion n (by omega) even
  · exact candidateConclusion_mono (by decide : 818 ≤ 1211) (Catalog7Parity1.Arithmetic.conclusion n (by omega) odd)

#print axioms seven_coprime_candidates
end A154258.ResidueCertificate.Core
