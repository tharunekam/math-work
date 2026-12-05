import FleetHelpers.ResidueCoverDensity
import FleetHelpers.BalancedJoinDensity

namespace FleetHelpers.ResidueCover

open Filter FleetHelpers.Erdos712
open scoped Topology

/-- One threshold in the uniformity works for every larger forbidden order
and every value satisfying the corresponding registered limit statement. -/
theorem uniform_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ k : ℕ, r < k → ∀ d : ℝ, HasDensity k r d →
      1-ε < d ∧ d ≤ 1 := by
  let diagonal (r : ℕ) := Classical.choose (exists_density (r+1) r)
  have realises (r : ℕ) : HasDensity (r+1) r (diagonal r) :=
    Classical.choose_spec (exists_density (r+1) r)
  have lim : Tendsto diagonal atTop (𝓝 1) :=
    tendsto_one (fun r => r+1) diagonal (Eventually.of_forall fun r => Nat.lt_succ_self r)
      (fun r _ => realises r)
  obtain ⟨R,future⟩ := eventually_atTop.mp ((tendsto_order.mp lim).1 (1-ε) (sub_lt_self 1 hε))
  refine ⟨R,?_⟩
  intro r hr k hk d hd
  exact ⟨(future r hr).trans_le (BalancedJoin.monotone_limit (Nat.le_succ r) hk (realises r) hd),
    (density_le_one_sub_inv_choose hk.le hd).trans (sub_le_self _ (by positivity))⟩

#print axioms uniform_near_one
end FleetHelpers.ResidueCover
