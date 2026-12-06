module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThreeAlternateUpper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1865,2685,3367,4190,4661,6051,7132,8534,9899,10831,13176,14845]

theorem attained : GlobalCubicCertificate.Attains row 23 8534 6859 18 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 6859 23≤8534 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyThreeAlternateUpper
#print axioms Erdos41.TwentyThreeAlternateUpper.attained
#print axioms Erdos41.TwentyThreeAlternateUpper.global_upper
