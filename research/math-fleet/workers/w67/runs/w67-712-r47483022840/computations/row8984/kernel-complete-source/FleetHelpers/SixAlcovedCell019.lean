import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell019 (a b c d e : ℝ)
    (h11 : 0 - e ≤ (-2))
    (s5 : e - a ≤ 2)
    (s0 : 1 ≤ c - a)
    (h4 : c - b ≤ 1)
    (s1 : 1 ≤ d - b)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨2,4,3,5,1⟩ weights ⟨((-2))-(0 - e),(2)-(e - a),(c - a)-(1),(1)-(c - b),(d - b)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h11, sub_nonneg.mpr s5, sub_nonneg.mpr s0, sub_nonneg.mpr h4, sub_nonneg.mpr s1, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
