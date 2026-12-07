module

prelude
public import CoreAvoidanceMathlib
public import CoreCoverPacking7
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem seven_mathlib_iff (n : Nat) : (∃ B, MathlibCandidate 7 B n) ↔ Sharp7.Shape n := by
  constructor
  · rintro ⟨B,h⟩
    exact (seven_coprime_iff n).mp ⟨B,candidate_mathlib_iff.mpr h⟩
  · intro h
    obtain ⟨B,rows⟩ := (seven_coprime_iff n).mpr h
    exact ⟨B,candidate_mathlib_iff.mp rows⟩

theorem cover_packing_mathlib_seven (n : Nat) :
    MathlibAvoids 6 n ↔ ∃ B, MathlibCandidate 7 B n :=
  (avoids_mathlib_iff 6 n).symm.trans ((avoids_6_iff n).trans (seven_mathlib_iff n).symm)

#print axioms seven_mathlib_iff
#print axioms cover_packing_mathlib_seven
end A154258.ResidueCertificate.Core
