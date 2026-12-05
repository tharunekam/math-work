import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region02 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h5 : b - c ≤ 0)
    (h9 : d - e ≤ 0)
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : e - c ≤ 1)
    (s4 : 2 ≤ d - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-b) (1 : ℝ) with s5 | s5
  · place_alcove ⟨5,3,4,1,2⟩ weights ⟨-2+d,e-d,1+b-e,c-b,1+a-c,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [h9], by linarith only [s5], by linarith only [h5], by linarith only [s0], by linarith only [h0]⟩
  · place_alcove ⟨5,2,4,1,3⟩ weights ⟨-2+d,1+b-d,-1+e-b,1+c-e,1+a-c,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [s1], by linarith only [s5], by linarith only [s2], by linarith only [s0], by linarith only [h0]⟩

end
end FleetHelpers.SixAlcoved
