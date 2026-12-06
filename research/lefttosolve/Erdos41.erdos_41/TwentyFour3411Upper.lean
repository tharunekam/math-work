module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFour3411Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1810,3284,3856,4892,5891,7234,8742,10034,11394,13644,15017,16551]

theorem attained : GlobalCubicCertificate.Attains row 24 3411 2662 21 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 2662 24≤3411 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFour3411Upper
#print axioms Erdos41.TwentyFour3411Upper.attained
#print axioms Erdos41.TwentyFour3411Upper.global_upper
