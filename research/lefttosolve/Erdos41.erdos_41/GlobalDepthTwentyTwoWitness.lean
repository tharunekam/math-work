module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.GlobalDepthTwentyTwoWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1340,1757,2564,3141,4765,5560,6591,7529,8427,10476,11314]

theorem attained : GlobalCubicCertificate.Attains row 22 4765 4096 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 4096 22≤4765 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.GlobalDepthTwentyTwoWitness
#print axioms Erdos41.GlobalDepthTwentyTwoWitness.attained
#print axioms Erdos41.GlobalDepthTwentyTwoWitness.global_upper
