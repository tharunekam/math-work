import PhysicalDecisionCore
namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def caseTree3 : Certificate := (.split 46 (.split 59 (.leaf [1,18,4,22]) (.split 54 (.leaf [1,18,4,22]) (.split 65 (.split 64 (.leaf [22,23]) (.split 66 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,18,22,4])))) (.leaf [22,23]))
theorem caseCheck3 : caseTree3.check intervalCaps 17 31276710627175 0 = true := by decide +kernel
theorem rightBound3 {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = 31276710627175) :
    count s 45 45 ≤ 17 := result free fixed caseTree3 caseCheck3
#print axioms rightBound3
end Erdos142Interval90.PhysicalDecision.Checked
