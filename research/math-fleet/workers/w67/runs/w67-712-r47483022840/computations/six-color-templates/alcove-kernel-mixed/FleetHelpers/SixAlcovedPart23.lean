import FleetHelpers.SixAlcovedCell003
import FleetHelpers.SixAlcovedCell022
import FleetHelpers.SixAlcovedCell026

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region23 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s1 : 1 ≤ d - b)
    (s2 : 1 ≤ e - c)
    (s3 : e - b ≤ 2)
    (s4 : d - a ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (d-0) (2 : ℝ) with s5 | s5
  · exact cell003 a b c d e h1 s0 s2 s3 s1 s5
  · rcases le_total (b-0) (1 : ℝ) with s6 | s6
    · exact cell022 a b c d e s5 s4 s0 s2 s3 s6
    · exact cell026 a b c d e s6 s1 s4 s0 s2 h10

end
end FleetHelpers.SixAlcoved
