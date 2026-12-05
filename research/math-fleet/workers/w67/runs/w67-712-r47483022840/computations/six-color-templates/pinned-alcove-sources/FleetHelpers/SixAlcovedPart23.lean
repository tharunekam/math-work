import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region23 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h10 : e - 0 ≤ 3)
    (s0 : 1 ≤ c - a)
    (s1 : 1 ≤ d - b)
    (s2 : 1 ≤ e - c)
    (s3 : e - b ≤ 2)
    (s4 : d - a ≤ 2)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (d-0) (2 : ℝ) with s5 | s5
  · place_alcove ⟨1,4,2,5,3⟩ weights ⟨a,-1+c-a,-1+e-c,2+b-e,-1+d-b,2-d⟩ using
      ⟨by linarith only [h1], by linarith only [s0], by linarith only [s2], by linarith only [s3], by linarith only [s1], by linarith only [s5]⟩
  · rcases le_total (b-0) (1 : ℝ) with s6 | s6
    · place_alcove ⟨2,5,3,1,4⟩ weights ⟨-2+d,2+a-d,-1+c-a,-1+e-c,2+b-e,1-b⟩ using
        ⟨by linarith only [s5], by linarith only [s4], by linarith only [s0], by linarith only [s2], by linarith only [s3], by linarith only [s6]⟩
    · place_alcove ⟨3,1,4,2,5⟩ weights ⟨-1+b,-1+d-b,2+a-d,-1+c-a,-1+e-c,3-e⟩ using
        ⟨by linarith only [s6], by linarith only [s1], by linarith only [s4], by linarith only [s0], by linarith only [s2], by linarith only [h10]⟩

end
end FleetHelpers.SixAlcoved
