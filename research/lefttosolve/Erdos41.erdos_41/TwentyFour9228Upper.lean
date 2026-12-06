module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFour9228Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1540,2389,3821,4752,6306,7063,9228,10684,12398,13425,15496,18050]

theorem attained : GlobalCubicCertificate.Attains row 24 9228 6859 18 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 6859 24≤9228 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFour9228Upper
#print axioms Erdos41.TwentyFour9228Upper.attained
#print axioms Erdos41.TwentyFour9228Upper.global_upper
