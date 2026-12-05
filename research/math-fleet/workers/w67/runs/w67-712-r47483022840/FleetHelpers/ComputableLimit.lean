import FleetHelpers.ComputableDensity
import FleetHelpers.TetrahedronDensity

namespace FleetHelpers.Erdos712

/-- The registered sequence has a unique limiting value, and the displayed
finite rational algorithm approximates that value at every binary precision. -/
theorem exists_unique_effectively_approximated_density {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    ∃! d : ℝ, HasDensity k r d ∧
      ∀ bits : ℕ, |(rationalDensityUpper k r (2 ^ bits) : ℝ) - d| < 1 / (2 : ℝ) ^ bits := by
  obtain ⟨d, hd⟩ := exists_density k r
  refine ⟨d, ⟨hd, fun bits ↦ rationalDensityUpper_dyadic_error bits hr hrk hd⟩, ?_⟩
  intro d' hd'
  exact density_unique hd'.1 hd

end FleetHelpers.Erdos712
