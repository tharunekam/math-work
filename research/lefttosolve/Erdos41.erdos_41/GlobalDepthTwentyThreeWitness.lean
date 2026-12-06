module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.GlobalDepthTwentyThreeWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1340,1757,2638,3860,4049,4914,6884,7265,9963,10843,12430,15150]

theorem attained : GlobalCubicCertificate.Attains row 23 9963 8000 19 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 8000 23≤9963 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.GlobalDepthTwentyThreeWitness
#print axioms Erdos41.GlobalDepthTwentyThreeWitness.attained
#print axioms Erdos41.GlobalDepthTwentyThreeWitness.global_upper
