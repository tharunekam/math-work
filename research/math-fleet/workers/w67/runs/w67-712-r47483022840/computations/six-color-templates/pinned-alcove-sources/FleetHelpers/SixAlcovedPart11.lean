import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region11 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h3 : a - b ≤ 0)
    (h6 : d - c ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : 2 ≤ d - 0)
    (s3 : e - a ≤ 2)
    (s4 : 1 ≤ e - c)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨4,5,2,1,3⟩ weights ⟨-2+d,1+c-d,-1+e-c,2+a-e,b-a,1-b⟩ using
      ⟨by linarith only [s2], by linarith only [h6], by linarith only [s4], by linarith only [s3], by linarith only [h3], by linarith only [s5]⟩
  · place_alcove ⟨5,1,3,2,4⟩ weights ⟨-1+b,-1+d-b,1+c-d,-1+e-c,2+a-e,1-a⟩ using
      ⟨by linarith only [s5], by linarith only [s1], by linarith only [h6], by linarith only [s4], by linarith only [s3], by linarith only [h0]⟩

end
end FleetHelpers.SixAlcoved
