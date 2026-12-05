import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region04 (a b c d e : ℝ)
    (h3 : a - b ≤ 0)
    (h8 : e - d ≤ 1)
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : 1 ≤ e - c)
    (s3 : b - 0 ≤ 1)
    (s4 : 1 ≤ c - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · rcases le_total (d-a) (1 : ℝ) with s6 | s6
    · place_alcove ⟨4,5,1,3,2⟩ weights ⟨-1+c,-1+e-c,1+d-e,1+a-d,b-a,1-b⟩ using
        ⟨by linarith only [s4], by linarith only [s2], by linarith only [h8], by linarith only [s6], by linarith only [h3], by linarith only [s3]⟩
    · place_alcove ⟨3,5,1,4,2⟩ weights ⟨-1+c,-1+e-c,2+a-e,-1+d-a,1+b-d,1-b⟩ using
        ⟨by linarith only [s4], by linarith only [s2], by linarith only [s5], by linarith only [s6], by linarith only [s1], by linarith only [s3]⟩
  · place_alcove ⟨2,5,1,4,3⟩ weights ⟨-1+c,1+a-c,-2+e-a,1+d-e,1+b-d,1-b⟩ using
      ⟨by linarith only [s4], by linarith only [s0], by linarith only [s5], by linarith only [h8], by linarith only [s1], by linarith only [s3]⟩

end
end FleetHelpers.SixAlcoved
