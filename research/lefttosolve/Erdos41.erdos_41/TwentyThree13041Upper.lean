module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThree13041Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1325,1772,2979,4063,4948,5425,7041,7476,9305,11208,13041,13966]

theorem attained : GlobalCubicCertificate.Attains row 23 13041 10648 21 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 10648 23≤13041 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyThree13041Upper
#print axioms Erdos41.TwentyThree13041Upper.attained
#print axioms Erdos41.TwentyThree13041Upper.global_upper
