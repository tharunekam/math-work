import WilsonBareActionMoments

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonFreeEnergy MeasureTheory Filter
open scoped BigOperators Topology

noncomputable def normalizedBareTrace (g : GaugeGroup) (d : Directions) : LocalObservable g where
  value N p x U := 1 - (bareAction g d).value N p x U
  continuous N p x := continuous_const.sub ((bareAction g d).continuous N p x)
  invariant N p x t U := by rw [(bareAction g d).invariant N p x t U]
  localSupport := by
    obtain ⟨stencil,h⟩ := (bareAction g d).localSupport
    refine ⟨stencil,?_⟩
    intro N p x
    dsimp only
    intro U V same
    rw [h N p x U V same]

theorem normalizedBareTrace_eq (g : GaugeGroup) (d : Directions) (N p : ℕ)
    (x : Site (latticeSize N p)) (U : Configuration g (latticeSize N p)) :
    (normalizedBareTrace g d).value N p x U =
      (((plaquette U x d.val.1 d.val.2).val.val.trace.re/((g.n+1 : ℕ):ℝ) : ℝ) : ℂ) := by
  change 1 - ((1 - _ / _ : ℝ) : ℂ) = _
  push_cast
  ring

private theorem telescoping {n : ℕ} (z : Fin n → ℂ) (bounded : ∀ i, ‖z i‖ ≤ 1) :
    ‖(∏ i, z i) - 1‖ ≤ ∑ i, ‖z i - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    let R := ∏ i : Fin n, z i.succ
    change ‖z 0*R-1‖ ≤ _
    rw [show z 0*R-1 = (z 0-1) + z 0*(R-1) by ring]
    calc
      _ ≤ ‖z 0-1‖ + ‖z 0*(R-1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add_left ((mul_le_mul_of_nonneg_right (bounded 0) (norm_nonneg _)).trans
          ((one_mul _).le.trans (ih (fun i => z i.succ) (fun i => bounded i.succ)))) _

theorem finite_normalized_trace_bound {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {n : ℕ} (d : Fin n → Directions) (x : Fin n → Site l) :
    ‖(∫ U : Configuration g l, ∏ i, (1 - ((action (plaquette U (x i) (d i).val.1 (d i).val.2) : ℝ) : ℂ))
      ∂wilsonLaw g l β haar) - 1‖ ≤ (n:ℝ)*6*averageAction l β haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let a := fun i (U : Configuration g l) => action (plaquette U (x i) (d i).val.1 (d i).val.2)
  let z := fun i U => 1 - (a i U : ℂ)
  let P := fun U => ∏ i, z i U
  have ha (i) : Continuous (a i) := by
    apply (action_continuous g).comp
    dsimp [plaquette]
    fun_prop
  have ai (i) : Integrable (a i) μ := (ha i).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have pc : Continuous P := continuous_finset_prod _ fun i _ =>
    continuous_const.sub (Complex.continuous_ofReal.comp (ha i))
  have intP := pc.integrable_of_hasCompactSupport (μ := μ) isClosed_closure.isCompact
  have hle (i) (U) : 0 ≤ a i U ∧ a i U ≤ 2 := WilsonNormalization.action_term_bounds _
  have zz (i) (U) : ‖z i U‖ ≤ 1 := by
    change ‖(1:ℂ)-(a i U : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hle i U).1,(hle i U).2]
  have diff (i) (U) : ‖z i U-1‖ = a i U := by
    change ‖1 - (a i U : ℂ) - 1‖ = a i U
    rw [show 1 - (a i U : ℂ) - 1 = -(a i U : ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hle i U).1]
  have bound (U) : ‖P U-1‖ ≤ ∑ i, a i U := by
    simpa only [diff] using telescoping (fun i => z i U) (fun i => zz i U)
  change ‖(∫ U, P U ∂μ)-1‖ ≤ _
  have eq : (∫ U, P U ∂μ)-1 = ∫ U, P U-1 ∂μ := by rw [integral_sub intP (integrable_const _),integral_const]; simp
  rw [eq]
  calc
    _ ≤ ∫ U, ∑ i, a i U ∂μ := norm_integral_le_of_norm_le (integrable_finset_sum _ fun i _ => ai i) (Eventually.of_forall bound)
    _ = ∑ i, ∫ U, a i U ∂μ := integral_finset_sum _ (fun i _ => ai i)
    _ ≤ ∑ _i : Fin n, 6*averageAction l β haar := Finset.sum_le_sum fun i _ => plaquette_action_bound β haar (x i) (d i)
    _ = _ := by simp [mul_assoc]

end W9061591.WilsonUV
