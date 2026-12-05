import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region16 (a b c d e : ℝ)
    (h2 : b - a ≤ 1)
    (h9 : d - e ≤ 0)
    (s0 : 1 ≤ c - a)
    (s1 : d - b ≤ 1)
    (s2 : 2 ≤ d - 0)
    (s3 : e - a ≤ 2)
    (s4 : c - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (1 : ℝ) with s5 | s5
  · place_alcove ⟨4,3,5,1,2⟩ weights ⟨-2+d,e-d,1+b-e,1+a-b,-1+c-a,2-c⟩ using
      ⟨by linarith only [s2], by linarith only [h9], by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [s4]⟩
  · place_alcove ⟨4,2,5,1,3⟩ weights ⟨-2+d,1+b-d,-1+e-b,2+a-e,-1+c-a,2-c⟩ using
      ⟨by linarith only [s2], by linarith only [s1], by linarith only [s5], by linarith only [s3], by linarith only [s0], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
