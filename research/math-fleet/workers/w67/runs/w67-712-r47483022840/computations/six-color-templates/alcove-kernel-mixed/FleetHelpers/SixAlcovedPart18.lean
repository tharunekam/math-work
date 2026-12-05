import FleetHelpers.SixAlcovedCell032
import FleetHelpers.SixAlcovedCell049
import FleetHelpers.SixAlcovedCell030

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region18 (a b c d e : ℝ)
    (h2 : b - a ≤ 1)
    (h7 : c - d ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s1 : d - b ≤ 1)
    (s2 : 2 ≤ d - 0)
    (s3 : 2 ≤ e - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-c) (1 : ℝ) with s4 | s4
  · rcases le_total (c-0) (2 : ℝ) with s5 | s5
    · exact cell032 a b c d e s2 s1 h2 s3 s4 s5
    · exact cell049 a b c d e s5 h7 s1 h2 s3 h10
  · exact cell030 a b c d e s2 s1 h2 s0 s4 h10

end
end FleetHelpers.SixAlcoved
