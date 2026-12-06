module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFour15836Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1540,2972,3567,4699,6290,7010,8394,10211,12041,13695,15836,17414]

theorem attained : GlobalCubicCertificate.Attains row 24 15836 12167 22 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 12167 24≤15836 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFour15836Upper
#print axioms Erdos41.TwentyFour15836Upper.attained
#print axioms Erdos41.TwentyFour15836Upper.global_upper
