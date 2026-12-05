import FleetHelpers.OneMore
import FleetHelpers.MissingDensity

namespace FleetHelpers.Erdos712

/-- Compare the limiting density with the exact one-extra-vertex optimum. -/
theorem density_le_one_more {k r : ℕ} {d : ℝ} (hr : r ≤ k) (hd : HasDensity k r d) :
    d ≤ ((((k + 1).choose r - (k / (k + 1 - r) + 1) : ℕ) : ℝ) /
      ((k + 1).choose r : ℝ)) := by
  simpa only [edgeDensity, FleetHelpers.cliqueExtremalNumber_one_more hr] using
    density_le_finite (m := k + 1) (by omega) hd

end FleetHelpers.Erdos712
