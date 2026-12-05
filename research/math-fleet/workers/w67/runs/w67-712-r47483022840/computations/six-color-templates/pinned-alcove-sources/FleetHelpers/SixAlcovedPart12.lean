import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region12 (a b c d e : ℝ)
    (h3 : a - b ≤ 0)
    (h6 : d - c ≤ 1)
    (h10 : e - 0 ≤ 3)
    (s0 : c - a ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : 2 ≤ d - 0)
    (s3 : 2 ≤ e - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (2 : ℝ) with s4 | s4
  · rcases le_total (b-0) (1 : ℝ) with s5 | s5
    · place_alcove ⟨3,5,2,1,4⟩ weights ⟨-2+d,1+c-d,1+a-c,-2+e-a,2+b-e,1-b⟩ using
        ⟨by linarith only [s2], by linarith only [h6], by linarith only [s0], by linarith only [s3], by linarith only [s4], by linarith only [s5]⟩
    · place_alcove ⟨4,1,3,2,5⟩ weights ⟨-1+b,-1+d-b,1+c-d,1+a-c,-2+e-a,3-e⟩ using
        ⟨by linarith only [s5], by linarith only [s1], by linarith only [h6], by linarith only [s0], by linarith only [s3], by linarith only [h10]⟩
  · place_alcove ⟨3,4,2,1,5⟩ weights ⟨-2+d,1+c-d,1+a-c,b-a,-2+e-b,3-e⟩ using
      ⟨by linarith only [s2], by linarith only [h6], by linarith only [s0], by linarith only [h3], by linarith only [s4], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
