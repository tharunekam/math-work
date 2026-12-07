import WilsonUVStatistics

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction MeasureTheory ProbabilityTheory

theorem normalized_pair_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hf : Integrable (fun u => (f u)^2) μ) (hh : Integrable (fun u => (h u)^2) μ)
    (mf : (∫ u, (f u)^2 ∂μ) = 1) (mh : (∫ u, (h u)^2 ∂μ) = 1) :
    ‖∫ u, (f u : ℂ)*(h u : ℂ) ∂μ‖ ≤ 1 := by
  let Q := fun u => ((f u)^2+(h u)^2)/2
  have hQ : Integrable Q μ := (hf.add hh).div_const _
  have total : (∫ u, Q u ∂μ) = 1 := by
    dsimp [Q]
    rw [integral_div,integral_add hf hh,mf,mh]
    norm_num
  have bound (u) : ‖(f u : ℂ)*(h u : ℂ)‖ ≤ Q u := by
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul]
    apply abs_le.mpr
    dsimp [Q]
    constructor <;> nlinarith [sq_nonneg (f u+h u),sq_nonneg (f u-h u)]
  exact (norm_integral_le_of_norm_le hQ (Filter.Eventually.of_forall bound)).trans total.le

theorem trace_pair_bound (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (i j k l : Axis) (ij : i ≠ j) (kl : k ≠ l) (N p : ℕ) (x y : Site (latticeSize N p)) :
    ‖∫ U, (standardizedTrace g s haar i j).value N p x U *
      (standardizedTrace g s haar k l).value N p y U ∂law g s haar N p‖ ≤ 1 := by
  have := WilsonHaar.compact_image g
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsProbabilityMeasure (law g s haar N p) := WilsonNormalization.law_probability _ haar
  let z := centeredValue g s haar i j N p x
  let w := centeredValue g s haar k l N p y
  have cz : Continuous z := Complex.continuous_re.comp ((standardizedTrace g s haar i j).continuous N p x)
  have cw : Continuous w := Complex.continuous_re.comp ((standardizedTrace g s haar k l).continuous N p y)
  have hz := (normalized_statistics g hg s hs haar i j ij N p x).2.1
  have hw := (normalized_statistics g hg s hs haar k l kl N p y).2.1
  exact normalized_pair_bound ((cz.pow 2).integrable_of_hasCompactSupport isClosed_closure.isCompact)
    ((cw.pow 2).integrable_of_hasCompactSupport isClosed_closure.isCompact) hz hw

end W9061591.WilsonUV
