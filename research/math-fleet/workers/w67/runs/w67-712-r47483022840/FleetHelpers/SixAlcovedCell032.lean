import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell032 (a b c d e : ℝ)
    (s2 : 2 ≤ d - 0)
    (s1 : d - b ≤ 1)
    (h2 : b - a ≤ 1)
    (s3 : 2 ≤ e - a)
    (s4 : e - c ≤ 1)
    (s5 : c - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,2,5,1,4⟩ weights ⟨(d - 0)-(2),(1)-(d - b),(1)-(b - a),(e - a)-(2),(1)-(e - c),(2)-(c - 0)⟩ using
    ⟨sub_nonneg.mpr s2, sub_nonneg.mpr s1, sub_nonneg.mpr h2, sub_nonneg.mpr s3, sub_nonneg.mpr s4, sub_nonneg.mpr s5⟩

end
end FleetHelpers.SixAlcoved
