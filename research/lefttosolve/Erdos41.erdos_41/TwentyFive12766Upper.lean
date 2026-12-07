module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyFive12766Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1810,3154,3692,4562,6087,8011,8822,10131,12766,14400,16604,18011,21530]

theorem attained : GlobalCubicCertificate.Attains row 25 12766 9261 20 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 9261 25≤12766 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.TwentyFive12766Upper
#print axioms Erdos41.TwentyFive12766Upper.attained
#print axioms Erdos41.TwentyFive12766Upper.global_upper
