module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThree6050Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1590,1779,2752,3992,4610,6050,6931,8055,9682,10951,13036,14975]

theorem attained : GlobalCubicCertificate.Attains row 23 6050 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 4913 23≤6050 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyThree6050Upper
#print axioms Erdos41.TwentyThree6050Upper.attained
#print axioms Erdos41.TwentyThree6050Upper.global_upper
