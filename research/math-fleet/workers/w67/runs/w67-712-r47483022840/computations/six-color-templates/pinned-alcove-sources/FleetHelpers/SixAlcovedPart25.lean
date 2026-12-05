import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region25 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h4 : c - b ≤ 1)
    (h6 : d - c ≤ 1)
    (h8 : e - d ≤ 1)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s3 : 2 ≤ e - b)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (d-0) (2 : ℝ) with s4 | s4
  · place_alcove ⟨1,3,2,5,4⟩ weights ⟨a,-1+c-a,1+b-c,-2+e-b,1+d-e,2-d⟩ using
      ⟨by linarith only [h1], by linarith only [s0], by linarith only [h4], by linarith only [s3], by linarith only [h8], by linarith only [s4]⟩
  · rcases le_total (d-a) (2 : ℝ) with s5 | s5
    · place_alcove ⟨2,4,3,1,5⟩ weights ⟨-2+d,2+a-d,-1+c-a,1+b-c,-2+e-b,3-e⟩ using
        ⟨by linarith only [s4], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s3], by linarith only [h10]⟩
    · place_alcove ⟨1,4,3,2,5⟩ weights ⟨a,-2+d-a,1+c-d,1+b-c,-2+e-b,3-e⟩ using
        ⟨by linarith only [h1], by linarith only [s5], by linarith only [h6], by linarith only [h4], by linarith only [s3], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
