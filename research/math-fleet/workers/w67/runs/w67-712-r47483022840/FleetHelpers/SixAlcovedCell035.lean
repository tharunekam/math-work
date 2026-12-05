import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell035 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (s5 : e - c ≤ 1)
    (s0 : c - a ≤ 1)
    (h3 : a - b ≤ 0)
    (s1 : 1 ≤ d - b)
    (s2 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,4,2,5,1⟩ weights ⟨((-2))-(0 - e),(1)-(e - c),(1)-(c - a),(0)-(a - b),(d - b)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr s5, sub_nonneg.mpr s0, sub_nonneg.mpr h3, sub_nonneg.mpr s1, sub_nonneg.mpr s2⟩

end
end FleetHelpers.SixAlcoved
