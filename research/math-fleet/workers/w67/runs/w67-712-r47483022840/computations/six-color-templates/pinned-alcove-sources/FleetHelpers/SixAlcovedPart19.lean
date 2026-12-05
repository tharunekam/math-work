import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region19 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h4 : c - b ≤ 1)
    (h11 : 0 - e ≤ (-2))
    (s0 : 1 ≤ c - a)
    (s1 : 1 ≤ d - b)
    (s2 : e - c ≤ 1)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · place_alcove ⟨2,4,3,5,1⟩ weights ⟨-2+e,2+a-e,-1+c-a,1+b-c,-1+d-b,2-d⟩ using
      ⟨by linarith only [h11], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s1], by linarith only [s4]⟩
  · place_alcove ⟨1,4,3,5,2⟩ weights ⟨a,-2+e-a,1+c-e,1+b-c,-1+d-b,2-d⟩ using
      ⟨by linarith only [h1], by linarith only [s5], by linarith only [s2], by linarith only [h4], by linarith only [s1], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
