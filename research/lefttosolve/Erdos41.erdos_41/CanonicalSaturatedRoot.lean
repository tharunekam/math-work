import CanonicalCubicRoot
import SaturatedCubicReduction

namespace Erdos41.CanonicalSaturatedRoot

/-- Exact original Erdős 41 signature expressed as the absence of the
normalized maximal and positively certified cubic witness. -/
theorem root_iff_no_saturated_witness :
    (type_of% @Erdos41.erdos_41) ↔
      ¬∃(D : Nat) (f : Nat → Nat),FrontierPositiveObstructions.Certificate D f :=
  SaturatedCubicReduction.obstruction CanonicalCubicRoot.failure_iff_limit_counterexample

theorem failure_iff_saturated_witness :
    (¬(type_of% @Erdos41.erdos_41)) ↔
      ∃(D : Nat) (f : Nat → Nat),FrontierPositiveObstructions.Certificate D f :=
  SaturatedCubicReduction.transfer CanonicalCubicRoot.failure_iff_limit_counterexample

end Erdos41.CanonicalSaturatedRoot
#print axioms Erdos41.CanonicalSaturatedRoot.root_iff_no_saturated_witness
#print axioms Erdos41.CanonicalSaturatedRoot.failure_iff_saturated_witness
