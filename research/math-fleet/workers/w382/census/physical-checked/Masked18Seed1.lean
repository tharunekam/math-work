import PhysicalMaskedDecision

namespace Erdos142Interval90.PhysicalMaskedDecision.Pilot
open FourTermInterval Erdos142Interval90.PhysicalDecision
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def proofTree : Certificate := (.leaf [5,20,20])

theorem limit32645443186688 {s : Nat → Bool} (free : Free s 90) (known : Known s 32645443186688) :
    count s 45 45 ≤ 19 :=
  sound free proofTree 19 32645443186688 0 known (by simp) (by decide +kernel)

#print axioms limit32645443186688
end Erdos142Interval90.PhysicalMaskedDecision.Pilot
