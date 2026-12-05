import FleetHelpers.SixAlcovedCell065
import FleetHelpers.SixAlcovedCell063

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region17 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h2 : b - a ≤ 1)
    (h7 : c - d ≤ 0)
    (h9 : d - e ≤ 0)
    (s1 : d - b ≤ 1)
    (s3 : e - a ≤ 2)
    (s4 : 2 ≤ c - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (1 : ℝ) with s5 | s5
  · exact cell065 a b c d e s4 h7 h9 s5 h2 h0
  · exact cell063 a b c d e s4 h7 s1 s5 s3 h0

end
end FleetHelpers.SixAlcoved
