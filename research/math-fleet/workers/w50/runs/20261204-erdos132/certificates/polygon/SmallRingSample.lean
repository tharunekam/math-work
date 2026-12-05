import PolygonResiduePairs

namespace Erdos132.SmallRingSample

open Erdos132.PolygonResiduePairs Erdos132.SmallRingWitnessData Erdos132.PolygonFieldTable

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Two triangles with each of the two exceptional angular parities. -/
theorem triangle_zero : stratum0.cases.all (verifies order3 3 3 0) = true := by decide
theorem triangle_half : stratum1.cases.all (verifies order3 3 3 1) = true := by decide

/-- The large-order end of the finite reduction, evaluated with the same
proof-producing predicate as the triangle examples. -/
theorem last_zero :
    verifies order25 25 25 0 (stratum68.cases[0]'(by decide)) = true := by decide

end Erdos132.SmallRingSample
#print axioms Erdos132.SmallRingSample.triangle_zero
#print axioms Erdos132.SmallRingSample.triangle_half
#print axioms Erdos132.SmallRingSample.last_zero
