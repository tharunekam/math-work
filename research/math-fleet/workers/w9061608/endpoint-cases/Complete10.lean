import Case10_2
import Case10_4
import Case10_5
import Case10_6
import Case10_8
import Case10_9
import Case10_0

namespace W9061608.GraphResolution.Cases10
open W9061608.GraphResolution.ExtendedGeometry

theorem longest_obstruction : LongestObstruction 10 := by
  apply EndpointCases.combine decode choices
  intro k less
  change k ≤ 6 at less
  interval_cases k
  · exact @B2.branch_excluded
  · exact @B4.branch_excluded
  · exact @B5.branch_excluded
  · exact @B6.branch_excluded
  · exact @B8.branch_excluded
  · exact @B9.branch_excluded
  · exact @B0.branch_excluded

end W9061608.GraphResolution.Cases10
