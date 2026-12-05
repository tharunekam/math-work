import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region01 (a b c d e : ℝ)
    (h5 : b - c ≤ 0)
    (h11 : 0 - e ≤ (-2))
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : e - c ≤ 1)
    (s3 : 1 ≤ d - a)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨3,5,2,4,1⟩ weights ⟨-2+e,1+c-e,1+a-c,-1+d-a,1+b-d,1-b⟩ using
      ⟨by linarith only [h11], by linarith only [s2], by linarith only [s0], by linarith only [s3], by linarith only [s1], by linarith only [s5]⟩
  · rcases le_total (e-b) (1 : ℝ) with s6 | s6
    · place_alcove ⟨4,2,3,5,1⟩ weights ⟨-2+e,1+b-e,c-b,1+a-c,-1+d-a,2-d⟩ using
        ⟨by linarith only [h11], by linarith only [s6], by linarith only [h5], by linarith only [s0], by linarith only [s3], by linarith only [s4]⟩
    · place_alcove ⟨4,1,3,5,2⟩ weights ⟨-1+b,-1+e-b,1+c-e,1+a-c,-1+d-a,2-d⟩ using
        ⟨by linarith only [s5], by linarith only [s6], by linarith only [s2], by linarith only [s0], by linarith only [s3], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
