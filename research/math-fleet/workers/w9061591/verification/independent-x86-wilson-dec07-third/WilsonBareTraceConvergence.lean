import WilsonBareTraceMoments
import WilsonTestQuadrature
import WilsonBareActionSmear
import WilsonSuitableTests

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonFreeEnergy WilsonQuadrature MeasureTheory Filter
open scoped Topology BigOperators

theorem smear_error_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) {B M : ℝ}
    (pos : 0 ≤ B) (hb : ∀ x, ‖t x‖ ≤ B) (mom : ∀ x, ‖C.finiteMoment N p v x - 1‖ ≤ M) :
    ‖C.smear N p v t - latticeTest C N p t‖ ≤ ((C.period p).val : ℝ)^(4*n)*(B*M) := by
  let A := Fin n → Site (C.period p*C.denominator N)
  let q := fun x : A => t (WithLp.toLp 2 fun i => C.place N p (x i))
  let m := C.finiteMoment N p v
  have h (x : A) : ‖q x*m x - q x‖ ≤ B*M := by
    rw [show q x*m x-q x=q x*(m x-1) by ring,norm_mul]
    exact mul_le_mul (hb _) (mom x) (norm_nonneg _) pos
  have b : ‖∑ x, (q x*m x - q x)‖ ≤ (Fintype.card A : ℝ)*(B*M) := by
    calc
      _ ≤ ∑ x, ‖q x*m x-q x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : A, B*M := Finset.sum_le_sum fun x _ => h x
      _ = _ := by simp
  have hp : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  unfold latticeTest WilsonFamily.smear
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  calc
    _ ≤ (C.mesh N)^(4*n)*((Fintype.card A : ℝ)*(B*M)) :=
      mul_le_mul_of_nonneg_left b (pow_nonneg hp _)
    _ = _ := by rw [← mul_assoc,mesh_cell_sum C N p n]

noncomputable def bareTraceFamily (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] : WilsonFamily g :=
  { family g s haar hp hh with
    Token := Directions
    insertion := fun N p d x => (normalizedBareTrace g d).value N p x }

theorem bareTraceRegular (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] : WilsonRegularity (bareTraceFamily g s haar) := by
  let h := family_regular g s hs haar hp hh
  exact ⟨h.running,fun N p v x => (normalizedBareTrace g v).continuous N p x,
    fun N p v x tr U => (normalizedBareTrace g v).invariant N p x tr U,fun v => (normalizedBareTrace g v).localSupport⟩

theorem bareTraceConverges (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    (bareTraceFamily g s haar).Converges id (fun _ _ => 1) := by
  let C := bareTraceFamily g s haar
  have reg := bareTraceRegular g s hs haar
  intro n v t
  obtain ⟨B,hB⟩ := (map_continuous t).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport t)
  refine ⟨eventually_suitable C t,fun _ => ∫ x, t x,?_,?_⟩
  · intro p inside
    have beta : Tendsto (fun N => C.beta N p) atTop atTop := by
      apply tendsto_atTop.mpr
      intro z
      filter_upwards [running_uniformly_large reg z] with N hn
      exact hn p
    let a := fun N => averageAction (C.period p*C.denominator N) (C.beta N p) haar
    have av : Tendsto a atTop (𝓝 0) := mean_action_tendsTo_zero g haar _ beta
    have error : Tendsto (fun N => C.smear N p v t-latticeTest C N p t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _)
        (fun N => smear_error_bound C N p v t ((norm_nonneg _).trans (hB 0)) hB
          (fun x => finite_normalized_trace_bound (C.beta N p) haar v x))
      simpa only [mul_zero] using av.const_mul ((n:ℝ)*6) |>.const_mul B |>.const_mul (((C.period p).val : ℝ)^(4*n))
    have combined := error.add (suitable_quadrature C p t inside)
    simpa only [sub_add_cancel,zero_add] using combined
  · simpa only [mul_one] using (tendsto_const_nhds (x := ∫ x, t x) (f := atTop))

theorem exists_bare_convergent (g : GaugeGroup) (s : ℝ) (hs : 0 < s) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧ C.Converges id (fun _ _ => 1) := by
  obtain ⟨μ,⟨hp,hh⟩,_⟩ := WilsonHaar.existsUnique_probability_haar g
  exact ⟨bareTraceFamily g s μ,bareTraceRegular g s hs μ,bareTraceConverges g s hs μ⟩

end W9061591.WilsonUV
