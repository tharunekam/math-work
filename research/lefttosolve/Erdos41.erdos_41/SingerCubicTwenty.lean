module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.SingerCubicTwenty

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

/-- A 20-term B₃ row under the unit cubic deadlines, with equality in its
own sharp bound at the fourteenth term. -/
theorem attained : GlobalCubicCertificate.Attains row 20 389 392 13 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 392 20≤389 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.SingerCubicTwenty
#print axioms Erdos41.SingerCubicTwenty.attained
#print axioms Erdos41.SingerCubicTwenty.global_upper
