import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell003 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (s0 : 1 ≤ c - a)
    (s2 : 1 ≤ e - c)
    (s3 : e - b ≤ 2)
    (s1 : 1 ≤ d - b)
    (s5 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨1,4,2,5,3⟩ weights ⟨(0)-(0 - a),(c - a)-(1),(e - c)-(1),(2)-(e - b),(d - b)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h1, sub_nonneg.mpr s0, sub_nonneg.mpr s2, sub_nonneg.mpr s3, sub_nonneg.mpr s1, sub_nonneg.mpr s5⟩

end
end FleetHelpers.SixAlcoved
