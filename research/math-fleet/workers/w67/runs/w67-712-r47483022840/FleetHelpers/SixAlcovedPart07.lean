import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region07 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h3 : a - b ≤ 0)
    (h6 : d - c ≤ 1)
    (h8 : e - d ≤ 1)
    (h11 : 0 - e ≤ (-2))
    (s1 : 1 ≤ d - b)
    (s3 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (2 : ℝ) with s4 | s4
  · rcases le_total (e-a) (2 : ℝ) with s5 | s5
    · place_alcove ⟨2,3,5,4,1⟩ weights ⟨-2+e,2+a-e,b-a,-1+d-b,1+c-d,1-c⟩ using
        ⟨by linarith only [h11], by linarith only [s5], by linarith only [h3], by linarith only [s1], by linarith only [h6], by linarith only [s3]⟩
    · place_alcove ⟨1,3,5,4,2⟩ weights ⟨a,-2+e-a,2+b-e,-1+d-b,1+c-d,1-c⟩ using
        ⟨by linarith only [h1], by linarith only [s5], by linarith only [s4], by linarith only [s1], by linarith only [h6], by linarith only [s3]⟩
  · place_alcove ⟨1,2,5,4,3⟩ weights ⟨a,b-a,-2+e-b,1+d-e,1+c-d,1-c⟩ using
      ⟨by linarith only [h1], by linarith only [h3], by linarith only [s4], by linarith only [h8], by linarith only [h6], by linarith only [s3]⟩

end
end FleetHelpers.SixAlcoved
