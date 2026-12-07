module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.DepthNineteen4539Upper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,3,8,26,43,107,210,375,506,571,723,1543,1833,2474,3049,3750,4539,5329,6169]

theorem attained : GlobalCubicCertificate.Attains row 19 4539 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 4913 19≤4539 :=
  GlobalCubicValue.upper (by decide) attained

end Erdos41.DepthNineteen4539Upper
#print axioms Erdos41.DepthNineteen4539Upper.attained
#print axioms Erdos41.DepthNineteen4539Upper.global_upper
