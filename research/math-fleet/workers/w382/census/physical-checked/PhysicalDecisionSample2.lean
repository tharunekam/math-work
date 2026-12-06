import PhysicalDecisionCore
namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def caseTree2 : Certificate := (.leaf [1,18,4,22])
theorem caseCheck2 : caseTree2.check intervalCaps 17 7589298112231 0 = true := by decide +kernel
theorem rightBound2 {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = 7589298112231) :
    count s 45 45 ≤ 17 := result free fixed caseTree2 caseCheck2
#print axioms rightBound2
end Erdos142Interval90.PhysicalDecision.Checked
