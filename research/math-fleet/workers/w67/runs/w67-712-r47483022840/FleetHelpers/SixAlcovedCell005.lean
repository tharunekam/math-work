import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell005 (a b c d e : ℝ)
    (h1 : 0 - a ≤ 0)
    (s5 : 2 ≤ e - a)
    (s2 : e - c ≤ 1)
    (h4 : c - b ≤ 1)
    (s1 : 1 ≤ d - b)
    (s4 : d - 0 ≤ 2)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨1,4,3,5,2⟩ weights ⟨(0)-(0 - a),(e - a)-(2),(1)-(e - c),(1)-(c - b),(d - b)-(1),(2)-(d - 0)⟩ using
    ⟨sub_nonneg.mpr h1, sub_nonneg.mpr s5, sub_nonneg.mpr s2, sub_nonneg.mpr h4, sub_nonneg.mpr s1, sub_nonneg.mpr s4⟩

end
end FleetHelpers.SixAlcoved
