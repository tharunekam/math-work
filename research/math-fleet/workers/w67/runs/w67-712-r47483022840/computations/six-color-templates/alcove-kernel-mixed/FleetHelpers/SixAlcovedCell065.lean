import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell065 (a b c d e : ℝ)
    (s4 : 2 ≤ c - 0)
    (h7 : c - d ≤ 0)
    (h9 : d - e ≤ 0)
    (s5 : e - b ≤ 1)
    (h2 : b - a ≤ 1)
    (h0 : a - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨5,4,1,2,3⟩ weights ⟨(c - 0)-(2),(0)-(c - d),(0)-(d - e),(1)-(e - b),(1)-(b - a),(1)-(a - 0)⟩ using
    ⟨sub_nonneg.mpr s4, sub_nonneg.mpr h7, sub_nonneg.mpr h9, sub_nonneg.mpr s5, sub_nonneg.mpr h2, sub_nonneg.mpr h0⟩

end
end FleetHelpers.SixAlcoved
