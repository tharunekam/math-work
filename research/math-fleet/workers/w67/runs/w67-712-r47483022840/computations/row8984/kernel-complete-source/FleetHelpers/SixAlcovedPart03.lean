import FleetHelpers.SixAlcovedCell036
import FleetHelpers.SixAlcovedCell020
import FleetHelpers.SixAlcovedCell006

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region03 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h3 : a - b ≤ 0)
    (h5 : b - c ≤ 0)
    (h8 : e - d ≤ 1)
    (h11 : 0 - e ≤ (-2))
    (s1 : d - b ≤ 1)
    (s4 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · rcases le_total (d-a) (1 : ℝ) with s6 | s6
    · exact cell036 a b c d e h11 h8 s6 h3 h5 s4
    · exact cell020 a b c d e h11 s5 s6 s1 h5 s4
  · exact cell006 a b c d e h1 s5 h8 s1 h5 s4

end
end FleetHelpers.SixAlcoved
