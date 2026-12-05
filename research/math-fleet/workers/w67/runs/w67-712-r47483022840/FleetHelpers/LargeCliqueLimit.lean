import FleetHelpers.BalancedJoinDensity
import FleetHelpers.DeCaenBound
import FleetHelpers.DeficitRange
import FleetHelpers.FiniteClique

/-! Large forbidden cliques in the registered Erdős 712 hypergraph problem. -/

namespace FleetHelpers.LargeCliqueLimit

open Filter FleetHelpers.Erdos712 FleetHelpers.DeficitLimit
open scoped Topology

noncomputable def density (r k : ℕ) : ℝ := Classical.choose (exists_density k r)

theorem hasDensity (r k : ℕ) : HasDensity k r (density r k) :=
  Classical.choose_spec (exists_density k r)

theorem diagonal (r : ℕ) : density r r = 0 := by
  apply density_unique (hasDensity r r)
  simpa only [HasDensity,edgeDensity,FleetHelpers.cliqueExtremalNumber_uniformity_eq_clique_size,
    Nat.cast_zero,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem normalized_limit (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (normalizedDeficit r (density r)) atTop (𝓝 (normalizedConstant r (density r))) := by
  apply tendsto_normalizedDeficit
  · intro k hk
    have bd := FleetHelpers.DeCaenBound.density_upper (by omega : 0 < r)
      ((le_max_right 2 r).trans hk) (hasDensity r k)
    exact bd.trans (sub_le_self 1 (by positivity))
  · intro i j hi hij
    exact FleetHelpers.BalancedJoin.monotone_limit ((le_max_right 2 r).trans hi) hij
      (hasDensity r i) (hasDensity r j)
  · intro k b hk hb
    exact FleetHelpers.BalancedJoin.limit hb hr ((le_max_right 2 r).trans hk)
      (hasDensity r k) (hasDensity r _)

theorem constant_range (r : ℕ) (hr : 2 ≤ r) :
    normalizedConstant r (density r) ∈ Set.Icc ((r-1).factorial : ℝ) (((r-1 : ℕ) : ℝ)^(r-1)) :=
  normalizedConstant_mem r hr _ (diagonal r) fun k hk =>
    FleetHelpers.DeCaenBound.density_upper (by omega) hk.le (hasDensity r k)

end FleetHelpers.LargeCliqueLimit
