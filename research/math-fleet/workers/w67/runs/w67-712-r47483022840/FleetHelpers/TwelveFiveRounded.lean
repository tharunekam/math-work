import FleetHelpers.RoundedDeletion

namespace FleetHelpers.TwelveFiveRounded

theorem density_upper_of_twelve
    (h12 : Hypergraph.cliqueExtremalNumber 12 3 5 ≤ 180)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 5 3 d) :
    d ≤ (353853 : ℝ) / 437800 := by
  have h := FleetHelpers.RoundedDeletion.density_le_rounded (by decide : 3 ≤ 12)
    h12 hd 188
  have hb : FleetHelpers.RoundedDeletion.bound 12 3 180 188 = 1061559 := by decide +kernel
  rw [hb, show 12+188=200 by rfl,
    show Nat.choose 200 3 = 1313400 by decide +kernel] at h
  norm_num at h ⊢
  exact h

end FleetHelpers.TwelveFiveRounded
