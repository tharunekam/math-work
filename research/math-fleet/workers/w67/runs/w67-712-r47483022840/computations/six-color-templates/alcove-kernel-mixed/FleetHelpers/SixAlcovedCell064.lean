import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell064 (a b c d e : ℝ)
    (s4 : 2 ≤ d - 0)
    (h9 : d - e ≤ 0)
    (s5 : e - b ≤ 1)
    (h5 : b - c ≤ 0)
    (s0 : c - a ≤ 1)
    (h0 : a - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨5,3,4,1,2⟩ weights ⟨(d - 0)-(2),(0)-(d - e),(1)-(e - b),(0)-(b - c),(1)-(c - a),(1)-(a - 0)⟩ using
    ⟨sub_nonneg.mpr s4, sub_nonneg.mpr h9, sub_nonneg.mpr s5, sub_nonneg.mpr h5, sub_nonneg.mpr s0, sub_nonneg.mpr h0⟩

end
end FleetHelpers.SixAlcoved
