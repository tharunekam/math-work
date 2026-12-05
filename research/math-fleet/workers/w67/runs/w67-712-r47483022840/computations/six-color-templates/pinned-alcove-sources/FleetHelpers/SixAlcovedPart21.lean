import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region21 (a b c d e : ℝ)
    (h2 : b - a ≤ 1)
    (h9 : d - e ≤ 0)
    (s0 : 1 ≤ c - a)
    (s1 : 1 ≤ d - b)
    (s2 : e - c ≤ 1)
    (s3 : 1 ≤ b - 0)
    (s4 : c - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · place_alcove ⟨4,1,5,2,3⟩ weights ⟨-1+b,-1+d-b,e-d,2+a-e,-1+c-a,2-c⟩ using
      ⟨by linarith only [s3], by linarith only [s1], by linarith only [h9], by linarith only [s5], by linarith only [s0], by linarith only [s4]⟩
  · rcases le_total (d-a) (2 : ℝ) with s6 | s6
    · place_alcove ⟨3,1,5,2,4⟩ weights ⟨-1+b,-1+d-b,2+a-d,-2+e-a,1+c-e,2-c⟩ using
        ⟨by linarith only [s3], by linarith only [s1], by linarith only [s6], by linarith only [s5], by linarith only [s2], by linarith only [s4]⟩
    · place_alcove ⟨2,1,5,3,4⟩ weights ⟨-1+b,1+a-b,-2+d-a,e-d,1+c-e,2-c⟩ using
        ⟨by linarith only [s3], by linarith only [h2], by linarith only [s6], by linarith only [h9], by linarith only [s2], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
