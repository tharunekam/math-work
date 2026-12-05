import PrimeDensity
import TuranExtrema
import ExtremalRatios

/-! The regular Turán number of the four-cycle, in the ratio of Problem 1.6 of
Tait and Timmons. Both extremal functions count oriented edges. Dividing each
extremum by two gives the ordinary edge convention and the same ratio. -/
namespace Ramsey552.TuranLimit
open Filter TuranExtrema
open scoped Topology

noncomputable def ratio (n : Nat) : ℝ := (exDirected n : ℝ) / (rexDirected n : ℝ)

theorem tends_to_one : Tendsto ratio atTop (𝓝 1) :=
  ExtremalRatios.tends_to_one exDirected rexDirected (ratio_squeeze PrimeDensity.primes)

#print axioms tends_to_one
end Ramsey552.TuranLimit
