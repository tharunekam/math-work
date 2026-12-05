import FleetHelpers.SevenFiveRegistered
import FleetHelpers.RoundedDeletion

/-! Rounded deletion gives a strict improvement on the seven-point upper
density bound for (5,3). The generic rounding theorem is already checked. -/

namespace FleetHelpers.SevenFiveDensity

theorem density_upper {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 5 3 d) :
    d ≤ (17369 : ℝ) / 20832 := by
  have h := FleetHelpers.RoundedDeletion.density_le_rounded (by decide : 3 ≤ 7)
    FleetHelpers.SevenFiveRegistered.upper_seven hd 57
  have hb : FleetHelpers.RoundedDeletion.bound 7 3 30 57 = 34738 := by decide +kernel
  rw [hb, show 7+57=64 by rfl, show Nat.choose 64 3 = 41664 by decide +kernel] at h
  norm_num at h ⊢
  exact h

end FleetHelpers.SevenFiveDensity
