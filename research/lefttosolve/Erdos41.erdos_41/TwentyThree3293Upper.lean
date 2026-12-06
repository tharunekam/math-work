module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThree3293Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1645,2320,2755,4007,4721,5815,6641,7563,9732,10901,13172,14568]

theorem attained : GlobalCubicCertificate.Attains row 23 3293 2662 21 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 2662 23≤3293 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyThree3293Upper
#print axioms Erdos41.TwentyThree3293Upper.attained
#print axioms Erdos41.TwentyThree3293Upper.global_upper
