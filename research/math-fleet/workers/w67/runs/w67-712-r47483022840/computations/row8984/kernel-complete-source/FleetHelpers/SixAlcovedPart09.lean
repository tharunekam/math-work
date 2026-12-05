import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region09 (a b c d e : ℝ)
    (h3 : a - b ≤ 0)
    (h8 : e - d ≤ 1)
    (s0 : c - a ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : d - 0 ≤ 2)
    (s3 : 1 ≤ c - 0)
    (s4 : 2 ≤ e - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (2 : ℝ) with s5 | s5
  · place_alcove ⟨2,4,1,5,3⟩ weights ⟨-1+c,1+a-c,-2+e-a,2+b-e,-1+d-b,2-d⟩ using
      ⟨by linarith only [s3], by linarith only [s0], by linarith only [s4], by linarith only [s5], by linarith only [s1], by linarith only [s2]⟩
  · place_alcove ⟨2,3,1,5,4⟩ weights ⟨-1+c,1+a-c,b-a,-2+e-b,1+d-e,2-d⟩ using
      ⟨by linarith only [s3], by linarith only [s0], by linarith only [h3], by linarith only [s5], by linarith only [h8], by linarith only [s2]⟩

end
end FleetHelpers.SixAlcoved
