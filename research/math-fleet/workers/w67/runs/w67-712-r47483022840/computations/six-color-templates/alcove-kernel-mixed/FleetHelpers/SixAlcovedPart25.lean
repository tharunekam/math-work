import FleetHelpers.SixAlcovedCell001
import FleetHelpers.SixAlcovedCell018
import FleetHelpers.SixAlcovedCell004

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region25 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h4 : c - b ≤ 1)
    (h6 : d - c ≤ 1)
    (h8 : e - d ≤ 1)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s3 : 2 ≤ e - b)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (d-0) (2 : ℝ) with s4 | s4
  · exact cell001 a b c d e h1 s0 h4 s3 h8 s4
  · rcases le_total (d-a) (2 : ℝ) with s5 | s5
    · exact cell018 a b c d e s4 s5 s0 h4 s3 h10
    · exact cell004 a b c d e h1 s5 h6 h4 s3 h10

end
end FleetHelpers.SixAlcoved
