import FleetHelpers.SixAlcovedBase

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
  · place_alcove ⟨3,4,2,5,1⟩ weights ⟨-2+e,1+c-e,1+a-c,b-a,-1+d-b,2-d⟩ using
      ⟨by linarith only [h11], by linarith only [s5], by linarith only [s0], by linarith only [h3], by linarith only [s1], by linarith only [s2]⟩
  · place_alcove ⟨3,4,1,5,2⟩ weights ⟨-1+c,-1+e-c,2+a-e,b-a,-1+d-b,2-d⟩ using
      ⟨by linarith only [s3], by linarith only [s5], by linarith only [s4], by linarith only [h3], by linarith only [s1], by linarith only [s2]⟩

end
end FleetHelpers.SixAlcoved
