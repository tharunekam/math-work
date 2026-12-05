import FleetHelpers.SixAlcovedCell064
import FleetHelpers.SixAlcovedCell062

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region02 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h5 : b - c ≤ 0)
    (h9 : d - e ≤ 0)
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : e - c ≤ 1)
    (s4 : 2 ≤ d - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (1 : ℝ) with s5 | s5
  · exact cell064 a b c d e s4 h9 s5 h5 s0 h0
  · exact cell062 a b c d e s4 s1 s5 s2 s0 h0

end
end FleetHelpers.SixAlcoved
