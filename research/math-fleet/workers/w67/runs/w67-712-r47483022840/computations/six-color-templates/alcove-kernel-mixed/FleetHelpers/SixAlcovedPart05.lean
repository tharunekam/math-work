import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region05 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h5 : b - c ≤ 0)
    (h8 : e - d ≤ 1)
    (s0 : c - a ≤ 1)
    (s2 : 1 ≤ e - c)
    (s3 : 1 ≤ b - 0)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · rcases le_total (d-a) (1 : ℝ) with s6 | s6
    · place_alcove ⟨5,1,2,4,3⟩ weights ⟨-1+b,c-b,-1+e-c,1+d-e,1+a-d,1-a⟩ using
        ⟨by linarith only [s3], by linarith only [h5], by linarith only [s2], by linarith only [h8], by linarith only [s6], by linarith only [h0]⟩
    · place_alcove ⟨4,1,2,5,3⟩ weights ⟨-1+b,c-b,-1+e-c,2+a-e,-1+d-a,2-d⟩ using
        ⟨by linarith only [s3], by linarith only [h5], by linarith only [s2], by linarith only [s5], by linarith only [s6], by linarith only [s4]⟩
  · place_alcove ⟨3,1,2,5,4⟩ weights ⟨-1+b,c-b,1+a-c,-2+e-a,1+d-e,2-d⟩ using
      ⟨by linarith only [s3], by linarith only [h5], by linarith only [s0], by linarith only [s5], by linarith only [h8], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
