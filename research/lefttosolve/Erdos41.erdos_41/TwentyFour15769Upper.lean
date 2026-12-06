module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFour15769Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1527,3142,3886,4944,6118,7063,8247,10227,10963,12827,15769,17212]

theorem attained : GlobalCubicCertificate.Attains row 24 15769 12167 22 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 12167 24≤15769 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFour15769Upper
#print axioms Erdos41.TwentyFour15769Upper.attained
#print axioms Erdos41.TwentyFour15769Upper.global_upper
