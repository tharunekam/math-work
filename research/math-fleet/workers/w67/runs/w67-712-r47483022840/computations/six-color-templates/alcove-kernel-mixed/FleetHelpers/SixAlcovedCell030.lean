import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell030 (a b c d e : ℝ)
    (s2 : 2 ≤ d - 0)
    (s1 : d - b ≤ 1)
    (h2 : b - a ≤ 1)
    (s0 : 1 ≤ c - a)
    (s4 : 1 ≤ e - c)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,2,4,1,5⟩ weights ⟨(d - 0)-(2),(1)-(d - b),(1)-(b - a),(c - a)-(1),(e - c)-(1),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s2, sub_nonneg.mpr s1, sub_nonneg.mpr h2, sub_nonneg.mpr s0, sub_nonneg.mpr s4, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
