module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThreeTailUpper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1877,2486,3387,4140,4802,5763,7043,7867,9679,10516,13205,14751]

theorem attained : GlobalCubicCertificate.Attains row 23 13205 10648 21 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 10648 23≤13205 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyThreeTailUpper
#print axioms Erdos41.TwentyThreeTailUpper.attained
#print axioms Erdos41.TwentyThreeTailUpper.global_upper
