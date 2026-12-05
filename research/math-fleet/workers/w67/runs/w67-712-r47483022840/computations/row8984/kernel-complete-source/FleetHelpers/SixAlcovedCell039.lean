import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell039 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (s2 : e - c ≤ 1)
    (s0 : c - a ≤ 1)
    (s3 : 1 ≤ d - a)
    (s1 : d - b ≤ 1)
    (s5 : b - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,5,2,4,1⟩ weights ⟨((-2))-(0 - e),(1)-(e - c),(1)-(c - a),(d - a)-(1),(1)-(d - b),(1)-(b - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr s2, sub_nonneg.mpr s0, sub_nonneg.mpr s3, sub_nonneg.mpr s1, sub_nonneg.mpr s5⟩

end
end FleetHelpers.SixAlcoved
