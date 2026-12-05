import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell022 (a b c d e : ℝ)
    (s5 : 2 ≤ d - 0)
    (s4 : d - a ≤ 2)
    (s0 : 1 ≤ c - a)
    (s2 : 1 ≤ e - c)
    (s3 : e - b ≤ 2)
    (s6 : b - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨2,5,3,1,4⟩ weights ⟨(d - 0)-(2),(2)-(d - a),(c - a)-(1),(e - c)-(1),(2)-(e - b),(1)-(b - 0)⟩ using
    ⟨sub_nonneg.mpr s5, sub_nonneg.mpr s4, sub_nonneg.mpr s0, sub_nonneg.mpr s2, sub_nonneg.mpr s3, sub_nonneg.mpr s6⟩

end
end FleetHelpers.SixAlcoved
