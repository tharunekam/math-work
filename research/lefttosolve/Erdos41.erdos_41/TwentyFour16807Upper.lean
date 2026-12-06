module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFour16807Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1647,2329,2764,4404,5368,6676,7883,9127,10667,12551,13632,16807,18844]

theorem attained : GlobalCubicCertificate.Attains row 24 16807 12167 22 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 12167 24≤16807 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFour16807Upper
#print axioms Erdos41.TwentyFour16807Upper.attained
#print axioms Erdos41.TwentyFour16807Upper.global_upper
