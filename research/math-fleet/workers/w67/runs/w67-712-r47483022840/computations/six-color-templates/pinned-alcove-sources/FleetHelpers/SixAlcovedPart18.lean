import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region18 (a b c d e : ℝ)
    (h2 : b - a ≤ 1)
    (h7 : c - d ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s1 : d - b ≤ 1)
    (s2 : 2 ≤ d - 0)
    (s3 : 2 ≤ e - a)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-c) (1 : ℝ) with s4 | s4
  · rcases le_total (c-0) (2 : ℝ) with s5 | s5
    · place_alcove ⟨3,2,5,1,4⟩ weights ⟨-2+d,1+b-d,1+a-b,-2+e-a,1+c-e,2-c⟩ using
        ⟨by linarith only [s2], by linarith only [s1], by linarith only [h2], by linarith only [s3], by linarith only [s4], by linarith only [s5]⟩
    · place_alcove ⟨4,3,1,2,5⟩ weights ⟨-2+c,d-c,1+b-d,1+a-b,-2+e-a,3-e⟩ using
        ⟨by linarith only [s5], by linarith only [h7], by linarith only [s1], by linarith only [h2], by linarith only [s3], by linarith only [h10]⟩
  · place_alcove ⟨3,2,4,1,5⟩ weights ⟨-2+d,1+b-d,1+a-b,-1+c-a,-1+e-c,3-e⟩ using
      ⟨by linarith only [s2], by linarith only [s1], by linarith only [h2], by linarith only [s0], by linarith only [s4], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
