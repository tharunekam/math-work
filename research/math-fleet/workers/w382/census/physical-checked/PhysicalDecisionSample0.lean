import PhysicalDecisionCore
namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def caseTree0 : Certificate := (.split 59 (.split 60 (.split 53 (.leaf [22,23]) (.split 63 (.leaf [22,23]) (.leaf [1,5,23,16]))) (.split 53 (.split 63 (.leaf [22,23]) (.leaf [22,20,1,1,1])) (.split 63 (.split 85 (.split 74 (.split 73 (.leaf [22,23]) (.leaf [22,23])) (.leaf [23,22])) (.leaf [1,1,23,20])) (.split 74 (.leaf [22,23]) (.leaf [22,23]))))) (.split 53 (.split 60 (.split 58 (.leaf [22,23]) (.split 63 (.leaf [22,23]) (.leaf [1,20,12,12]))) (.split 63 (.leaf [22,7,16]) (.leaf [22,7,16]))) (.split 60 (.split 63 (.split 58 (.leaf [22,23]) (.leaf [1,5,23,4,12])) (.leaf [1,5,23,4,12])) (.split 63 (.leaf [22,23]) (.leaf [22,23])))))
theorem caseCheck0 : caseTree0.check intervalCaps 16 31804531573431 0 = true := by decide +kernel
theorem rightBound0 {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = 31804531573431) :
    count s 45 45 ≤ 16 := result free fixed caseTree0 caseCheck0
#print axioms rightBound0
end Erdos142Interval90.PhysicalDecision.Checked
