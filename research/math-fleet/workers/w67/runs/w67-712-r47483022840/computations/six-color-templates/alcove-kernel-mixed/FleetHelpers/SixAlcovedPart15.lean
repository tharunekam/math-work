import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region15 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h2 : b - a ≤ 1)
    (h8 : e - d ≤ 1)
    (s0 : 1 ≤ c - a)
    (s1 : d - b ≤ 1)
    (s2 : d - 0 ≤ 2)
    (s4 : 1 ≤ e - c)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (b-0) (1 : ℝ) with s5 | s5
  · place_alcove ⟨1,5,2,4,3⟩ weights ⟨a,-1+c-a,-1+e-c,1+d-e,1+b-d,1-b⟩ using
      ⟨by linarith only [h1], by linarith only [s0], by linarith only [s4], by linarith only [h8], by linarith only [s1], by linarith only [s5]⟩
  · place_alcove ⟨2,1,3,5,4⟩ weights ⟨-1+b,1+a-b,-1+c-a,-1+e-c,1+d-e,2-d⟩ using
      ⟨by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [s4], by linarith only [h8], by linarith only [s2]⟩

end
end FleetHelpers.SixAlcoved
