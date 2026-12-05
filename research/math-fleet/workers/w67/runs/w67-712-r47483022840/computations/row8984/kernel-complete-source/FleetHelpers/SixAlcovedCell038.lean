import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell038 (a b c d e : ℝ)
    (s2 : 2 ≤ d - 0)
    (h6 : d - c ≤ 1)
    (s0 : c - a ≤ 1)
    (s3 : 2 ≤ e - a)
    (s4 : e - b ≤ 2)
    (s5 : b - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,5,2,1,4⟩ weights ⟨(d - 0)-(2),(1)-(d - c),(1)-(c - a),(e - a)-(2),(2)-(e - b),(1)-(b - 0)⟩ using
    ⟨sub_nonneg.mpr s2, sub_nonneg.mpr h6, sub_nonneg.mpr s0, sub_nonneg.mpr s3, sub_nonneg.mpr s4, sub_nonneg.mpr s5⟩

end
end FleetHelpers.SixAlcoved
