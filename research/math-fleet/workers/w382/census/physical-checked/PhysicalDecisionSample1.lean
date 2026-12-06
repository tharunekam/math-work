import PhysicalDecisionCore
namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def caseTree1 : Certificate := (.leaf [22,23])
theorem caseCheck1 : caseTree1.check intervalCaps 16 32608170874599 0 = true := by decide +kernel
theorem rightBound1 {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = 32608170874599) :
    count s 45 45 ≤ 16 := result free fixed caseTree1 caseCheck1
#print axioms rightBound1
end Erdos142Interval90.PhysicalDecision.Checked
