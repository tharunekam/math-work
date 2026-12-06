module

prelude
public import Core8Coprime
public import CoreSharp8
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem eight_coprime_iff (n : Nat) : (∃ B, CandidateConclusion 8 B n) ↔ Sharp8.Shape n := by
  rcases Classical.em (n < 92) with small | large
  · exact Sharp8.finite_iff small
  · have ge : 92 ≤ n := by omega
    have existsRows : ∃ B, CandidateConclusion 8 B n := ⟨2038,eight_coprime_candidates n ge⟩
    have shape : Sharp8.Shape n := by unfold Sharp8.Shape; omega
    exact ⟨fun _ => shape, fun _ => existsRows⟩

#print axioms eight_coprime_iff
end A154258.ResidueCertificate.Core
