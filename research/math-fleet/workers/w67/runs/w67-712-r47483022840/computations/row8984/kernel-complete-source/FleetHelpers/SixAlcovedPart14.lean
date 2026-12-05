import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region14 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h2 : b - a ≤ 1)
    (h7 : c - d ≤ 0)
    (s1 : d - b ≤ 1)
    (s2 : d - 0 ≤ 2)
    (s3 : 2 ≤ e - a)
    (s4 : e - c ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨1,5,3,4,2⟩ weights ⟨a,-2+e-a,1+c-e,d-c,1+b-d,1-b⟩ using
      ⟨by linarith only [h1], by linarith only [s3], by linarith only [s4], by linarith only [h7], by linarith only [s1], by linarith only [s5]⟩
  · place_alcove ⟨2,1,4,5,3⟩ weights ⟨-1+b,1+a-b,-2+e-a,1+c-e,d-c,2-d⟩ using
      ⟨by linarith only [s5], by linarith only [h2], by linarith only [s3], by linarith only [s4], by linarith only [h7], by linarith only [s2]⟩

end
end FleetHelpers.SixAlcoved
