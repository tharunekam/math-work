import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell033 (a b c d e : ℝ)
    (s3 : 1 ≤ c - 0)
    (s5 : 1 ≤ e - c)
    (s4 : e - a ≤ 2)
    (h3 : a - b ≤ 0)
    (s1 : 1 ≤ d - b)
    (s2 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,4,1,5,2⟩ weights ⟨(c - 0)-(1),(e - c)-(1),(2)-(e - a),(0)-(a - b),(d - b)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr s3, sub_nonneg.mpr s5, sub_nonneg.mpr s4, sub_nonneg.mpr h3, sub_nonneg.mpr s1, sub_nonneg.mpr s2⟩

end
end FleetHelpers.SixAlcoved
