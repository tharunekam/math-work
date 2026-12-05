import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell047 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (s6 : e - b ≤ 1)
    (h5 : b - c ≤ 0)
    (s0 : c - a ≤ 1)
    (s3 : 1 ≤ d - a)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨4,2,3,5,1⟩ weights ⟨((-2))-(0 - e),(1)-(e - b),(0)-(b - c),(1)-(c - a),(d - a)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr s6, sub_nonneg.mpr h5, sub_nonneg.mpr s0, sub_nonneg.mpr s3, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
