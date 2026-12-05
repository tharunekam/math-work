import FleetHelpers.RoundedDeletion

/-! Conditional density consequence of the eleven-point five-clique
upper bound; this does not certify the native finite census. -/
namespace FleetHelpers.ElevenFiveRounded

theorem density_upper_of_eleven
    (h11 : Hypergraph.cliqueExtremalNumber 11 3 5 ≤ 136)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 5 3 d) :
    d ≤ (33925 : ℝ) / 41664 := by
  have h := FleetHelpers.RoundedDeletion.density_le_rounded (by decide : 3 ≤ 11)
    h11 hd 53
  have hb : FleetHelpers.RoundedDeletion.bound 11 3 136 53 = 33925 := by decide +kernel
  rw [hb, show 11+53=64 by rfl, show Nat.choose 64 3 = 41664 by decide +kernel] at h
  norm_num at h ⊢
  exact h

end FleetHelpers.ElevenFiveRounded
