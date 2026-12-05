import FleetHelpers.UniformityComparison
import FleetHelpers.GiraudDensity
import FleetHelpers.CyclicThreeDensity
import FleetHelpers.BalancedJoinDensity

namespace FleetHelpers.UniformityLift

open FleetHelpers.Erdos712

/-- The cyclic triple construction transfers to any higher uniformity with
the same positive gap between uniformity and forbidden clique size. -/
theorem cyclic_gap (g t : ℕ) {d : ℝ} (hd : HasDensity ((g+4)+t) (3+t) d) :
    1-4/((g+3 : ℕ) : ℝ)^2 ≤ d := by
  obtain ⟨e,he⟩ := exists_density (g+4) 3
  exact (CyclicThree.cyclic_density (q := g+3) (by omega) he).trans
    (density_iterate t (by omega : 3 ≤ g+4) he hd)

/-- Giraud's five-vertex construction supplies the same lower bound for
all strict forbidden clique sizes at each uniformity at least four. -/
theorem giraud_all {r k : ℕ} {d : ℝ} (hr : 4 ≤ r) (hk : r < k) (hd : HasDensity k r d) :
    11/16 ≤ d := by
  obtain ⟨e,he⟩ := exists_density 5 4
  obtain ⟨f,hf⟩ := exists_density (r+1) r
  have transport : HasDensity (5+(r-4)) (4+(r-4)) f := by
    simpa only [show 5+(r-4) = r+1 by omega,show 4+(r-4) = r by omega] using hf
  exact (GiraudDensity.giraud he).trans ((density_iterate (r-4) (by decide : 4 ≤ 5) he transport).trans
    (BalancedJoin.monotone_limit (by omega : r ≤ r+1) hk hf hd))

#print axioms cyclic_gap
#print axioms giraud_all
end FleetHelpers.UniformityLift
