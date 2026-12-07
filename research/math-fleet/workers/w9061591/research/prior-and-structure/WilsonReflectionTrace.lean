import WilsonLatticeReflection
import WilsonUVStatistics

namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonUV WilsonLocalEnergy MeasureTheory
open scoped BigOperators

theorem fixed_spatial_trace (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    (N p : ℕ) (t i j : Axis) (hi : i ≠ t) (hj : j ≠ t) (x : Site (latticeSize N p))
    (fixed : -x t = x t) (U : Configuration g (latticeSize N p)) :
    centeredValue g s haar i j N p x (reflectConfig t U) = centeredValue g s haar i j N p x U := by
  have site : reflected t x = x := by
    funext k
    by_cases same : k=t
    · subst k
      simpa only [reflected,if_pos rfl] using fixed
    · simp [reflected,same]
  let μ := law g s haar N p
  let f := fun V : Configuration g (latticeSize N p) => traceReal (plaquette V x i j)
  change standard μ f (reflectConfig t U) = standard μ f U
  have e : f (reflectConfig t U) = f U := by
    dsimp only [f]
    rw [spatial_plaquette t i j hi hj,site]
  unfold standard
  rw [e]

theorem fixed_slice_unit_norm (g : GaugeGroup) (simple : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (N p : ℕ) (t i j : Axis) (hi : i ≠ t) (hj : j ≠ t) (ij : i ≠ j)
    (x : Site (latticeSize N p)) (fixed : -x t = x t) :
    let μ := law g s haar N p
    let z := centeredValue g s haar i j N p x
    (∫ U, z U ∂μ) = 0 ∧ (∫ U, z (reflectConfig t U) * z U ∂μ) = 1 := by
  obtain ⟨centered,normed,_⟩ := normalized_statistics g simple s hs haar i j ij N p x
  refine ⟨centered,?_⟩
  simpa only [fixed_spatial_trace g s haar N p t i j hi hj x fixed, ←pow_two] using normed

end W9061591.WilsonReflection
