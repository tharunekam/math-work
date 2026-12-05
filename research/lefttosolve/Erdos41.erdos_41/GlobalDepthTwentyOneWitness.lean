module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.GlobalDepthTwentyOneWitness

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358]

/-- A 21-term B₃ row of cubic price 5284/4913, attained at rank 17. -/
theorem attained : GlobalCubicCertificate.Attains row 21 5284 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 4913 21≤5284 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.GlobalDepthTwentyOneWitness
#print axioms Erdos41.GlobalDepthTwentyOneWitness.attained
#print axioms Erdos41.GlobalDepthTwentyOneWitness.global_upper
