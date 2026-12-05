import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell001 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (s0 : 1 ≤ c - a)
    (h4 : c - b ≤ 1)
    (s3 : 2 ≤ e - b)
    (h8 : e - d ≤ 1)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨1,3,2,5,4⟩ weights ⟨(0)-(0 - a),(c - a)-(1),(1)-(c - b),(e - b)-(2),(1)-(e - d),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h1, sub_nonneg.mpr s0, sub_nonneg.mpr h4, sub_nonneg.mpr s3, sub_nonneg.mpr h8, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
