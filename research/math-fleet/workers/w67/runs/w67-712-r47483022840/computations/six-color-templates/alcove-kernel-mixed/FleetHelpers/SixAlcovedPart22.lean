import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region22 (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h2 : b - a ≤ 1)
    (h4 : c - b ≤ 1)
    (h9 : d - e ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s1 : 1 ≤ d - b)
    (s4 : 2 ≤ c - 0)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · place_alcove ⟨5,2,1,3,4⟩ weights ⟨-2+c,1+b-c,-1+d-b,e-d,2+a-e,1-a⟩ using
      ⟨by linarith only [s4], by linarith only [h4], by linarith only [s1], by linarith only [h9], by linarith only [s5], by linarith only [h0]⟩
  · rcases le_total (d-a) (2 : ℝ) with s6 | s6
    · place_alcove ⟨4,2,1,3,5⟩ weights ⟨-2+c,1+b-c,-1+d-b,2+a-d,-2+e-a,3-e⟩ using
        ⟨by linarith only [s4], by linarith only [h4], by linarith only [s1], by linarith only [s6], by linarith only [s5], by linarith only [h10]⟩
    · place_alcove ⟨3,2,1,4,5⟩ weights ⟨-2+c,1+b-c,1+a-b,-2+d-a,e-d,3-e⟩ using
        ⟨by linarith only [s4], by linarith only [h4], by linarith only [h2], by linarith only [s6], by linarith only [h9], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
