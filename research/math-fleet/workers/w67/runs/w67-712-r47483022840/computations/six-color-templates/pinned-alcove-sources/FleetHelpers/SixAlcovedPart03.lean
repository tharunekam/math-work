import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

set_option maxHeartbeats 3000000 in
theorem region03 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (h3 : a - b ≤ 0)
    (h5 : b - c ≤ 0)
    (h8 : e - d ≤ 1)
    (h11 : 0 - e ≤ (-2))
    (s1 : d - b ≤ 1)
    (s4 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  rcases le_total (e-a) (2 : ℝ) with s5 | s5
  · rcases le_total (d-a) (1 : ℝ) with s6 | s6
    · place_alcove ⟨3,4,5,2,1⟩ weights ⟨-2+e,1+d-e,1+a-d,b-a,c-b,1-c⟩ using
        ⟨by linarith only [h11], by linarith only [h8], by linarith only [s6], by linarith only [h3], by linarith only [h5], by linarith only [s4]⟩
    · place_alcove ⟨2,4,5,3,1⟩ weights ⟨-2+e,2+a-e,-1+d-a,1+b-d,c-b,1-c⟩ using
        ⟨by linarith only [h11], by linarith only [s5], by linarith only [s6], by linarith only [s1], by linarith only [h5], by linarith only [s4]⟩
  · place_alcove ⟨1,4,5,3,2⟩ weights ⟨a,-2+e-a,1+d-e,1+b-d,c-b,1-c⟩ using
      ⟨by linarith only [h1], by linarith only [s5], by linarith only [h8], by linarith only [s1], by linarith only [h5], by linarith only [s4]⟩

end
end FleetHelpers.SixAlcoved
