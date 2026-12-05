import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region13 (a b c d e : ℝ)
    (h2 : b - a ≤ 1)
    (h7 : c - d ≤ 0)
    (h11 : 0 - e ≤ (-2))
    (s0 : 1 ≤ c - a)
    (s1 : d - b ≤ 1)
    (s2 : d - 0 ≤ 2)
    (s3 : e - a ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s4 | s4
  · place_alcove ⟨2,5,3,4,1⟩ weights ⟨-2+e,2+a-e,-1+c-a,d-c,1+b-d,1-b⟩ using
      ⟨by linarith only [h11], by linarith only [s3], by linarith only [s0], by linarith only [h7], by linarith only [s1], by linarith only [s4]⟩
  · rcases le_total (e-b) (1 : ℝ) with s5 | s5
    · place_alcove ⟨3,2,4,5,1⟩ weights ⟨-2+e,1+b-e,1+a-b,-1+c-a,d-c,2-d⟩ using
        ⟨by linarith only [h11], by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [h7], by linarith only [s2]⟩
    · place_alcove ⟨3,1,4,5,2⟩ weights ⟨-1+b,-1+e-b,2+a-e,-1+c-a,d-c,2-d⟩ using
        ⟨by linarith only [s4], by linarith only [s5], by linarith only [s3], by linarith only [s0], by linarith only [h7], by linarith only [s2]⟩

end
end FleetHelpers.SixAlcoved
