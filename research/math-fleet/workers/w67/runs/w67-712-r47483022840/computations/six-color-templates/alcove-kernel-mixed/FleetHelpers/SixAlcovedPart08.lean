import FleetHelpers.SixAlcovedCell035
import FleetHelpers.SixAlcovedCell033

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region08 (a b c d e : ℝ)
    (h3 : a - b ≤ 0)
    (h11 : 0 - e ≤ (-2))
    (s0 : c - a ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : d - 0 ≤ 2)
    (s3 : 1 ≤ c - 0)
    (s4 : e - a ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-c) (1 : ℝ) with s5 | s5
  · exact cell035 a b c d e h11 s5 s0 h3 s1 s2
  · exact cell033 a b c d e s3 s5 s4 h3 s1 s2

end
end FleetHelpers.SixAlcoved
