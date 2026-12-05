import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region24 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h2 : b - a ≤ 1)
    (h6 : d - c ≤ 1)
    (h10 : e - 0 ≤ 3)
    (s2 : 1 ≤ e - c)
    (s3 : e - b ≤ 2)
    (s4 : 2 ≤ d - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨1,5,3,2,4⟩ weights ⟨a,-2+d-a,1+c-d,-1+e-c,2+b-e,1-b⟩ using
      ⟨by linarith only [h1], by linarith only [s4], by linarith only [h6], by linarith only [s2], by linarith only [s3], by linarith only [s5]⟩
  · place_alcove ⟨2,1,4,3,5⟩ weights ⟨-1+b,1+a-b,-2+d-a,1+c-d,-1+e-c,3-e⟩ using
      ⟨by linarith only [s5], by linarith only [h2], by linarith only [s4], by linarith only [h6], by linarith only [s2], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
