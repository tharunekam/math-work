import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell036 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (h8 : e - d ≤ 1)
    (s6 : d - a ≤ 1)
    (h3 : a - b ≤ 0)
    (h5 : b - c ≤ 0)
    (s4 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,4,5,2,1⟩ weights ⟨((-2))-(0 - e),(1)-(e - d),(1)-(d - a),(0)-(a - b),(0)-(b - c),(1)-(c - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr h8, sub_nonneg.mpr s6, sub_nonneg.mpr h3, sub_nonneg.mpr h5, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
