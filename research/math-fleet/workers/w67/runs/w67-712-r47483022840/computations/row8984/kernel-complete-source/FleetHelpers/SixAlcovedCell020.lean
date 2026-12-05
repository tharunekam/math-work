import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell020 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (s5 : e - a ≤ 2)
    (s6 : 1 ≤ d - a)
    (s1 : d - b ≤ 1)
    (h5 : b - c ≤ 0)
    (s4 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨2,4,5,3,1⟩ weights ⟨((-2))-(0 - e),(2)-(e - a),(d - a)-(1),(1)-(d - b),(0)-(b - c),(1)-(c - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr s5, sub_nonneg.mpr s6, sub_nonneg.mpr s1, sub_nonneg.mpr h5, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
