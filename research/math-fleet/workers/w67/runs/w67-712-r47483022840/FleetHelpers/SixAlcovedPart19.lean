import FleetHelpers.SixAlcovedCell019
import FleetHelpers.SixAlcovedCell005

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region19 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h4 : c - b ≤ 1)
    (h11 : 0 - e ≤ (-2))
    (s0 : 1 ≤ c - a)
    (s1 : 1 ≤ d - b)
    (s2 : e - c ≤ 1)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · exact cell019 a b c d e h11 s5 s0 h4 s1 s4
  · exact cell005 a b c d e h1 s5 s2 h4 s1 s4

end
end FleetHelpers.SixAlcoved
