import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell034 (a b c d e : ℝ)
    (s2 : 2 ≤ d - 0)
    (h6 : d - c ≤ 1)
    (s0 : c - a ≤ 1)
    (h3 : a - b ≤ 0)
    (s4 : 2 ≤ e - b)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,4,2,1,5⟩ weights ⟨(d - 0)-(2),(1)-(d - c),(1)-(c - a),(0)-(a - b),(e - b)-(2),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s2, sub_nonneg.mpr h6, sub_nonneg.mpr s0, sub_nonneg.mpr h3, sub_nonneg.mpr s4, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
