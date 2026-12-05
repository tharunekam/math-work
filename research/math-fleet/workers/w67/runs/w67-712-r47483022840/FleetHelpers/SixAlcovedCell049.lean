import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell049 (a b c d e : ℝ)
    (s5 : 2 ≤ c - 0)
    (h7 : c - d ≤ 0)
    (s1 : d - b ≤ 1)
    (h2 : b - a ≤ 1)
    (s3 : 2 ≤ e - a)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨4,3,1,2,5⟩ weights ⟨(c - 0)-(2),(0)-(c - d),(1)-(d - b),(1)-(b - a),(e - a)-(2),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s5, sub_nonneg.mpr h7, sub_nonneg.mpr s1, sub_nonneg.mpr h2, sub_nonneg.mpr s3, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
