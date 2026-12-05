import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell042 (a b c d e : ℝ)
    (s5 : 1 ≤ b - 0)
    (s1 : 1 ≤ d - b)
    (h6 : d - c ≤ 1)
    (s0 : c - a ≤ 1)
    (s3 : 2 ≤ e - a)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨4,1,3,2,5⟩ weights ⟨(b - 0)-(1),(d - b)-(1),(1)-(d - c),(1)-(c - a),(e - a)-(2),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s5, sub_nonneg.mpr s1, sub_nonneg.mpr h6, sub_nonneg.mpr s0, sub_nonneg.mpr s3, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
