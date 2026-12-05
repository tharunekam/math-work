import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell026 (a b c d e : ℝ)
    (s6 : 1 ≤ b - 0)
    (s1 : 1 ≤ d - b)
    (s4 : d - a ≤ 2)
    (s0 : 1 ≤ c - a)
    (s2 : 1 ≤ e - c)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨3,1,4,2,5⟩ weights ⟨(b - 0)-(1),(d - b)-(1),(2)-(d - a),(c - a)-(1),(e - c)-(1),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s6, sub_nonneg.mpr s1, sub_nonneg.mpr s4, sub_nonneg.mpr s0, sub_nonneg.mpr s2, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
