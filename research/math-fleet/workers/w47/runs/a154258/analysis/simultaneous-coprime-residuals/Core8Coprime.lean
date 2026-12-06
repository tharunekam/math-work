module

prelude
public import CoreSmall8
public import CoreCatalog8Parity0
public import CoreCatalog8Parity1

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open A154258.ResidueCertificate

theorem eight_coprime_candidates (n : Nat) (large : 92 ≤ n) :
    CandidateConclusion 8 2038 n := by
  rcases Classical.em (n < 2041) with small | small
  · exact Small8.conclusion n large small
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · exact candidateConclusion_mono (by decide : 1389 ≤ 2038) (Catalog8Parity0.Arithmetic.conclusion n (by omega) even)
  · exact Catalog8Parity1.Arithmetic.conclusion n (by omega) odd

#print axioms eight_coprime_candidates
end A154258.ResidueCertificate.Core
