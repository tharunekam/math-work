import WilsonTwoPlaquetteMarginal
import WilsonMarginalVariation

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped ENNReal

/-- The deviation from product Haar holds for every measurable two-holonomy event. -/
theorem separated_plaquette_event_bound {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k)
    (s : Set (g.image × g.image)) (hs : MeasurableSet s) :
    |(Measure.map (fun U => (plaquette U x i j,plaquette U y i j)) (wilsonLaw g l β haar)).real s -
      (haar.prod haar).real s| ≤ ((Real.exp (12*|β|))^2-1)/((Real.exp (12*|β|))^2+1) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let z := fun U : Configuration g l => (plaquette U x i j,plaquette U y i j)
  have obs (a : Site l) : Measurable (fun U : Configuration g l => plaquette U a i j) := by
    apply Continuous.measurable
    dsimp only [plaquette]
    fun_prop
  have mz : Measurable z := (obs x).prodMk (obs y)
  have : IsProbabilityMeasure (Measure.map z μ) := by
    constructor
    rw [Measure.map_apply mz MeasurableSet.univ]
    simp
  let K := (ENNReal.ofReal (Real.exp (12*|β|)))^2
  have kreal : K.toReal = (Real.exp (12*|β|))^2 := by
    rw [show K = (ENNReal.ofReal (Real.exp (12*|β|)))^2 from rfl,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have one : 1 ≤ K.toReal := by
    rw [kreal]
    have h : 1 ≤ Real.exp (12*|β|) := Real.one_le_exp (by positivity)
    calc
      1 = (1:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_one h 2
  have again (F : g.image × g.image → ℝ≥0∞) (mF : Measurable F) :
      (∫⁻ u, F u ∂Measure.map z μ) ≤ K*(∫⁻ u, F u ∂haar.prod haar) ∧
      (∫⁻ u, F u ∂haar.prod haar) ≤ K*(∫⁻ u, F u ∂Measure.map z μ) := by
    rw [lintegral_map mF mz,lintegral_prod_symm F mF.aemeasurable]
    exact (separated_plaquette_pair_bounds large β haar x y i j k distinct other away F mF).symm
  have cap := WilsonVariation.test_comparison_events (Measure.map z μ) (haar.prod haar)
    K (by dsimp [K]; finiteness) one again s hs
  simpa only [kreal] using cap

/-- Couplings tending to zero force convergence in event probabilities uniformly over the
volume, separated observation sites, and even the choice of the measured event. -/
theorem vanishing_coupling_pair_events {g : GaugeGroup} (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (β : ℕ → ℝ)
    (weak : Filter.Tendsto β Filter.atTop (nhds 0)) (l : ℕ → ℕ+) (large : ∀ n, 1 < (l n).val)
    (x y : (n : ℕ) → Site (l n)) (i j k : ℕ → Axis) (distinct : ∀ n, i n ≠ j n)
    (other : ∀ n, k n ≠ j n) (away : ∀ n, y n (k n) ≠ x n (k n))
    (s : ℕ → Set (g.image × g.image)) (meas : ∀ n, MeasurableSet (s n)) :
    Filter.Tendsto (fun n =>
      |(Measure.map (fun U => (plaquette U (x n) (i n) (j n),plaquette U (y n) (i n) (j n)))
        (wilsonLaw g (l n) (β n) haar)).real (s n) - (haar.prod haar).real (s n)|)
      Filter.atTop (nhds 0) := by
  let bound := fun r : ℝ => ((Real.exp (12*|r|))^2-1)/((Real.exp (12*|r|))^2+1)
  have cont : Continuous bound := by
    have h : Continuous (fun r : ℝ => Real.exp (12*|r|)^2) := by fun_prop
    exact (h.sub continuous_const).div (h.add continuous_const)
      (fun r => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))
  have limit := (cont.tendsto 0).comp weak
  have zero : bound 0 = 0 := by norm_num [bound]
  rw [zero] at limit
  exact squeeze_zero (fun n => abs_nonneg _)
    (fun n => separated_plaquette_event_bound (large n) (β n) haar (x n) (y n) (i n) (j n) (k n)
      (distinct n) (other n) (away n) (s n) (meas n)) limit

end W9061591.WilsonLocalEnergy
end
