import FleetHelpers.RoundedDeletion

/-! W67 disjoint K5^3 continuation. The finite order-ten upper bound
is a hypothesis here, not a kernel-certified fact. -/
namespace FleetHelpers.TenFiveRounded

theorem density_upper_of_ten
    (h10 : Hypergraph.cliqueExtremalNumber 10 3 5 ≤ 100)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 5 3 d) :
    d ≤ (8513 : ℝ) / 10416 := by
  have h := FleetHelpers.RoundedDeletion.density_le_rounded (by decide : 3 ≤ 10)
    h10 hd 54
  have hb : FleetHelpers.RoundedDeletion.bound 10 3 100 54 = 34052 := by decide +kernel
  rw [hb, show 10+54=64 by rfl, show Nat.choose 64 3 = 41664 by decide +kernel] at h
  norm_num at h ⊢
  exact h

end FleetHelpers.TenFiveRounded
