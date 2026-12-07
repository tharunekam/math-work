import PhysicalMaskedDecision

namespace Erdos142Interval90.PhysicalMaskedDecision.Pilot
open FourTermInterval Erdos142Interval90.PhysicalDecision
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def proofTree : Certificate := (.leaf [9,20,16])

theorem limit29488040538112 {s : Nat → Bool} (free : Free s 90) (known : Known s 29488040538112) :
    count s 45 45 ≤ 19 :=
  sound free proofTree 19 29488040538112 0 known (by simp) (by decide +kernel)

#print axioms limit29488040538112
end Erdos142Interval90.PhysicalMaskedDecision.Pilot
