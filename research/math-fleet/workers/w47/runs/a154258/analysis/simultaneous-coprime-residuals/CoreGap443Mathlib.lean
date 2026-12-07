module

prelude
public import CoreAvoidanceMathlib
public import CoreFirstGap

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem gap_mathlib_443 :
    MathlibCandidate 14 402 443 ∧ (∀ k B, MathlibCandidate k B 443 → k≤14) ∧
    MathlibAvoids 14 443 ∧ ¬MathlibAvoids 15 443 :=
  ⟨candidate_mathlib_iff.mp Gap443.packing_realized,
   fun _ _ h => Gap443.packing_bound (candidate_mathlib_iff.mpr h),
   (avoids_mathlib_iff 14 443).mp Gap443.avoids_fourteen,
   fun h => Gap443.fifteen_hit ((avoids_mathlib_iff 15 443).mpr h)⟩

#print axioms gap_mathlib_443
end A154258.ResidueCertificate.Core
