import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region20 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h4 : c - b ≤ 1)
    (h9 : d - e ≤ 0)
    (s0 : 1 ≤ c - a)
    (s2 : e - c ≤ 1)
    (s3 : b - 0 ≤ 1)
    (s4 : 2 ≤ d - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · place_alcove ⟨3,5,4,1,2⟩ weights ⟨-2+d,e-d,2+a-e,-1+c-a,1+b-c,1-b⟩ using
      ⟨by linarith only [s4], by linarith only [h9], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s3]⟩
  · rcases le_total (d-a) (2 : ℝ) with s6 | s6
    · place_alcove ⟨2,5,4,1,3⟩ weights ⟨-2+d,2+a-d,-2+e-a,1+c-e,1+b-c,1-b⟩ using
        ⟨by linarith only [s4], by linarith only [s6], by linarith only [s5], by linarith only [s2], by linarith only [h4], by linarith only [s3]⟩
    · place_alcove ⟨1,5,4,2,3⟩ weights ⟨a,-2+d-a,e-d,1+c-e,1+b-c,1-b⟩ using
        ⟨by linarith only [h1], by linarith only [s6], by linarith only [h9], by linarith only [s2], by linarith only [h4], by linarith only [s3]⟩

end
end FleetHelpers.SixAlcoved
