import FleetHelpers.SixAlcovedCell039
import FleetHelpers.SixAlcovedCell047
import FleetHelpers.SixAlcovedCell043

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region01 (a b c d e : ℝ)
    (h5 : b - c ≤ 0)
    (h11 : 0 - e ≤ (-2))
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : e - c ≤ 1)
    (s3 : 1 ≤ d - a)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · exact cell039 a b c d e h11 s2 s0 s3 s1 s5
  · rcases le_total (e-b) (1 : ℝ) with s6 | s6
    · exact cell047 a b c d e h11 s6 h5 s0 s3 s4
    · exact cell043 a b c d e s5 s6 s2 s0 s3 s4

end
end FleetHelpers.SixAlcoved
