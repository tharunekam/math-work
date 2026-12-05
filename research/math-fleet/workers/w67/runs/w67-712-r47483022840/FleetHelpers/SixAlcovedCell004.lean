import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell004 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (s5 : 2 ≤ d - a)
    (h6 : d - c ≤ 1)
    (h4 : c - b ≤ 1)
    (s3 : 2 ≤ e - b)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨1,4,3,2,5⟩ weights ⟨(0)-(0 - a),(d - a)-(2),(1)-(d - c),(1)-(c - b),(e - b)-(2),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr h1, sub_nonneg.mpr s5, sub_nonneg.mpr h6, sub_nonneg.mpr h4, sub_nonneg.mpr s3, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
