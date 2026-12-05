import FleetHelpers.SixAlcovedBase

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
  · place_alcove ⟨5,4,1,2,3⟩ weights ⟨-2+c,d-c,e-d,1+b-e,1+a-b,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [h7], by linarith only [h9], by linarith only [s5], by linarith only [h2], by linarith only [h0]⟩
  · place_alcove ⟨5,3,1,2,4⟩ weights ⟨-2+c,d-c,1+b-d,-1+e-b,2+a-e,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [h7], by linarith only [s1], by linarith only [s5], by linarith only [s3], by linarith only [h0]⟩

end
end FleetHelpers.SixAlcoved
