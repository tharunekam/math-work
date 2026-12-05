import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region00 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h3 : a - b ≤ 0)
    (h5 : b - c ≤ 0)
    (h7 : c - d ≤ 0)
    (h11 : 0 - e ≤ (-2))
    (s2 : e - c ≤ 1)
    (s3 : d - a ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s4 | s4
  · place_alcove ⟨4,5,2,3,1⟩ weights ⟨-2+e,1+c-e,d-c,1+a-d,b-a,1-b⟩ using
      ⟨by linarith only [h11], by linarith only [s2], by linarith only [h7], by linarith only [s3], by linarith only [h3], by linarith only [s4]⟩
  · rcases le_total (e-b) (1 : ℝ) with s5 | s5
    · place_alcove ⟨5,2,3,4,1⟩ weights ⟨-2+e,1+b-e,c-b,d-c,1+a-d,1-a⟩ using
        ⟨by linarith only [h11], by linarith only [s5], by linarith only [h5], by linarith only [h7], by linarith only [s3], by linarith only [h0]⟩
    · place_alcove ⟨5,1,3,4,2⟩ weights ⟨-1+b,-1+e-b,1+c-e,d-c,1+a-d,1-a⟩ using
        ⟨by linarith only [s4], by linarith only [s5], by linarith only [s2], by linarith only [h7], by linarith only [s3], by linarith only [h0]⟩

end
end FleetHelpers.SixAlcoved
