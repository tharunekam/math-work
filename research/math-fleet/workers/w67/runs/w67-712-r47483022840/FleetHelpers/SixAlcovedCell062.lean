import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell062 (a b c d e : ℝ)
    (s4 : 2 ≤ d - 0)
    (s1 : d - b ≤ 1)
    (s5 : 1 ≤ e - b)
    (s2 : e - c ≤ 1)
    (s0 : c - a ≤ 1)
    (h0 : a - 0 ≤ 1)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨5,2,4,1,3⟩ weights ⟨(d - 0)-(2),(1)-(d - b),(e - b)-(1),(1)-(e - c),(1)-(c - a),(1)-(a - 0)⟩ using
    ⟨sub_nonneg.mpr s4, sub_nonneg.mpr s1, sub_nonneg.mpr s5, sub_nonneg.mpr s2, sub_nonneg.mpr s0, sub_nonneg.mpr h0⟩

end
end FleetHelpers.SixAlcoved
