import OccupancyWeights
import PrimeNumberTheoremAnd.Consequences

open Filter Asymptotics Finset
open scoped Topology BigOperators

namespace A154258.Occupancy

theorem exact_residue_prime_window {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (haq : a < q) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ x : ℝ in atTop, (v-u)*x/(2*(q.totient:ℝ)) ≤
      (primeWindow q a (u*x) (v*x)).card*Real.log (v*x) := by
  apply prime_window_lower q a hq u v hu huv
  simpa only [thetaAP,primesThrough,Finset.sum_filter] using
    (chebyshev_asymptotic_pnt hq ha haq)

end A154258.Occupancy

#print axioms A154258.Occupancy.exact_residue_prime_window
