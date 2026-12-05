import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region06 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h5 : b - c ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s0 : c - a ≤ 1)
    (s1 : d - b ≤ 1)
    (s2 : 1 ≤ e - c)
    (s4 : 2 ≤ d - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · place_alcove ⟨5,2,3,1,4⟩ weights ⟨-2+d,1+b-d,c-b,-1+e-c,2+a-e,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [s1], by linarith only [h5], by linarith only [s2], by linarith only [s5], by linarith only [h0]⟩
  · place_alcove ⟨4,2,3,1,5⟩ weights ⟨-2+d,1+b-d,c-b,1+a-c,-2+e-a,3-e⟩ using
      ⟨by linarith only [s4], by linarith only [s1], by linarith only [h5], by linarith only [s0], by linarith only [s5], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
