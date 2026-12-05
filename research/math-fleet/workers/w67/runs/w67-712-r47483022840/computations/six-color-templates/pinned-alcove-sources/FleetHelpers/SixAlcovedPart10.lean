import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region10 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h3 : a - b ≤ 0)
    (h9 : d - e ≤ 0)
    (s0 : c - a ≤ 1)
    (s1 : 1 ≤ d - b)
    (s2 : 2 ≤ d - 0)
    (s4 : e - c ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨4,5,3,1,2⟩ weights ⟨-2+d,e-d,1+c-e,1+a-c,b-a,1-b⟩ using
      ⟨by linarith only [s2], by linarith only [h9], by linarith only [s4], by linarith only [s0], by linarith only [h3], by linarith only [s5]⟩
  · place_alcove ⟨5,1,4,2,3⟩ weights ⟨-1+b,-1+d-b,e-d,1+c-e,1+a-c,1-a⟩ using
      ⟨by linarith only [s5], by linarith only [s1], by linarith only [h9], by linarith only [s4], by linarith only [s0], by linarith only [h0]⟩

end
end FleetHelpers.SixAlcoved
