import FleetHelpers.BlowupDensity
import FleetHelpers.FiniteClique

namespace FleetHelpers

open Filter
open scoped Topology

/-- Blowing up the complete `r`-uniform family on `a < k` vertices gives
the balanced complete `a`-partite family on `a * m` vertices. -/
theorem choose_mul_pow_le_cliqueExtremalNumber {a r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hrk : r ≤ k) (ha : a < k) :
    a.choose r * m ^ r ≤ Hypergraph.cliqueExtremalNumber (a * m) r k := by
  simpa only [cliqueExtremalNumber_of_lt (r := r) ha] using
    extremal_mul_pow_le_extremal_mul a m hr hrk

/-- The corresponding density inequality with denominators cleared. -/
theorem factorial_mul_choose_mul_choose_le_extremal {a r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hrk : r ≤ k) (ha : a < k) :
    (r.factorial * a.choose r) * (a * m).choose r ≤
      a ^ r * Hypergraph.cliqueExtremalNumber (a * m) r k := by
  obtain ⟨H, hu, hf, hc⟩ := exists_cliqueExtremalNumber_family a hrk
  have hcard : H.card = a.choose r := hc.trans (cliqueExtremalNumber_of_lt ha)
  simpa only [hcard] using family_factorial_mul_choose_le_extremal H hu hf hr hrk m

/-- Any limit of the registered normalized extremal counts is bounded below
by the limiting density of the balanced `a`-partite construction. -/
theorem multicolourDensity_le_of_tendsto {a r k : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hra : r ≤ a) (ha : a < k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * a.choose r / (a : ℝ) ^ r ≤ d := by
  simpa only [cliqueExtremalNumber_of_lt (r := r) ha] using
    extremalDensity_le_of_tendsto a hr (hra.trans ha.le) hd

/-- Taking `k - 1` vertex classes gives the multipartite Turán lower bound. -/
theorem turanPartiteDensity_le_of_tendsto {r k : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hk : r < k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * (k - 1).choose r / ((k - 1 : ℕ) : ℝ) ^ r ≤ d := by
  exact multicolourDensity_le_of_tendsto (a := k - 1) hr (by omega) (by omega) hd

end FleetHelpers
