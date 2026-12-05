import FleetHelpers.SixAlcovedBase

namespace FleetHelpers.SixAlcoved
noncomputable section

theorem cell018 (a b c d e : ℝ)
    (s4 : 2 ≤ d - 0)
    (s5 : d - a ≤ 2)
    (s0 : 1 ≤ c - a)
    (h4 : c - b ≤ 1)
    (s3 : 2 ≤ e - b)
    (h10 : e - 0 ≤ 3)
    : Covered (prefixVec a b c d e) := by
  place_alcove ⟨2,4,3,1,5⟩ weights ⟨(d - 0)-(2),(2)-(d - a),(c - a)-(1),(1)-(c - b),(e - b)-(2),(3)-(e - 0)⟩ using
    ⟨sub_nonneg.mpr s4, sub_nonneg.mpr s5, sub_nonneg.mpr s0, sub_nonneg.mpr h4, sub_nonneg.mpr s3, sub_nonneg.mpr h10⟩

end
end FleetHelpers.SixAlcoved
