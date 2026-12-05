import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell043 (a b c d e : ℝ)
    (s5 : 1 ≤ b - 0)
    (s6 : 1 ≤ e - b)
    (s2 : e - c ≤ 1)
    (s0 : c - a ≤ 1)
    (s3 : 1 ≤ d - a)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨4,1,3,5,2⟩ weights ⟨(b - 0)-(1),(e - b)-(1),(1)-(e - c),(1)-(c - a),(d - a)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr s5, sub_nonneg.mpr s6, sub_nonneg.mpr s2, sub_nonneg.mpr s0, sub_nonneg.mpr s3, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
