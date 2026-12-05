import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell006 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (s5 : 2 ≤ e - a)
    (h8 : e - d ≤ 1)
    (s1 : d - b ≤ 1)
    (h5 : b - c ≤ 0)
    (s4 : c - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨1,4,5,3,2⟩ weights ⟨(0)-(0 - a),(e - a)-(2),(1)-(e - d),(1)-(d - b),(0)-(b - c),(1)-(c - 0)⟩ using
    ⟨sub_nonneg.mpr h1, sub_nonneg.mpr s5, sub_nonneg.mpr h8, sub_nonneg.mpr s1, sub_nonneg.mpr h5, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
