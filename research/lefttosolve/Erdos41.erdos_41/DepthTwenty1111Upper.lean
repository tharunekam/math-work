module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.DepthTwenty1111Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]

theorem attained : GlobalCubicCertificate.Attains row 20 1111 1125 14 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 1125 20≤1111 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.DepthTwenty1111Upper
#print axioms Erdos41.DepthTwenty1111Upper.attained
#print axioms Erdos41.DepthTwenty1111Upper.global_upper
