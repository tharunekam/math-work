import FleetHelpers.SixAlcovedCell038
import FleetHelpers.SixAlcovedCell042
import FleetHelpers.SixAlcovedCell034

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region12 (a b c d e : ℝ)
    (h3 : a - b ≤ 0)
    (h6 : d - c ≤ 1)
    (h10 : e - 0 ≤ 3)
    (s0 : c - a ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : 2 ≤ d - 0)
    (s3 : 2 ≤ e - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (2 : ℝ) with s4 | s4
  · rcases le_total (b-0) (1 : ℝ) with s5 | s5
    · exact cell038 a b c d e s2 h6 s0 s3 s4 s5
    · exact cell042 a b c d e s5 s1 h6 s0 s3 h10
  · exact cell034 a b c d e s2 h6 s0 h3 s4 h10

end
end FleetHelpers.SixAlcoved
