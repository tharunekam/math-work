module

prelude
public import Core7Coprime
public import CoreSharp7
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem seven_coprime_iff (n : Nat) : (∃ B, CandidateConclusion 7 B n) ↔ Sharp7.Shape n := by
  rcases Classical.em (n < 69) with small | large
  · exact Sharp7.finite_iff small
  · have ge : 69 ≤ n := by omega
    have existsRows : ∃ B, CandidateConclusion 7 B n := ⟨1211,seven_coprime_candidates n ge⟩
    have shape : Sharp7.Shape n := by unfold Sharp7.Shape; omega
    exact ⟨fun _ => shape, fun _ => existsRows⟩

#print axioms seven_coprime_iff
end A154258.ResidueCertificate.Core
