import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell063 (a b c d e : ℝ)
    (s4 : 2 ≤ c - 0)
    (h7 : c - d ≤ 0)
    (s1 : d - b ≤ 1)
    (s5 : 1 ≤ e - b)
    (s3 : e - a ≤ 2)
    (h0 : a - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨5,3,1,2,4⟩ weights ⟨(c - 0)-(2),(0)-(c - d),(1)-(d - b),(e - b)-(1),(2)-(e - a),(1)-(a - 0)⟩ using
    ⟨sub_nonneg.mpr s4, sub_nonneg.mpr h7, sub_nonneg.mpr s1, sub_nonneg.mpr s5, sub_nonneg.mpr s3, sub_nonneg.mpr h0⟩

end
end FleetHelpers.SixAlcoved
