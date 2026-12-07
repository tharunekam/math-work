import WilsonSmoothLimitBound
import WilsonTraceShortDistance

namespace W9061591.WilsonShortDistance
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter MeasureTheory
open scoped Topology

theorem timePair_separated {r : ℝ} (positive : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  have leftTime : time ((Hierarchy.timePair r) 0) = -(r/2) := by
    change Fin.snoc _ _ (Fin.last 3) = _
    rw [Fin.snoc_last]
    exact Fin.append_left _ _ (0 : Fin 1)
  have rightTime : time ((Hierarchy.timePair r) 1) = r/2 := by
    change Fin.snoc _ _ (Fin.last 3) = _
    rw [Fin.snoc_last]
    exact Fin.append_right _ _ (0 : Fin 1)
  have ne : (Hierarchy.timePair r) 0 ≠ (Hierarchy.timePair r) 1 := by
    intro eq
    have e := congrArg time eq
    rw [leftTime,rightTime] at e
    linarith
  change Function.Injective (Hierarchy.timePair r).ofLp
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

noncomputable def averagedTraceTwo {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (r : ℝ) : ℂ :=
  T.correlation none (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (Hierarchy.timePair r)

theorem averaged_trace_bound {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (P : T.Properties order) (v : C.Token)
    (represents : T.project v = ⟨4,T.centeredTrace⟩)
    (bound : ∀ N p x, ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) : ‖averagedTraceTwo T r‖ ≤ 1 := by
  have h := WilsonKernel.smooth_Wilson_limit_bound P.wilson (fun _ : Fin 2 => v)
    (P.reconstruction.smooth none _).continuousOn bound (timePair_separated hr)
  simpa only [averagedTraceTwo,Function.comp_def,represents] using h

theorem phase_difference_diverges {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (P : T.Properties order) (v : C.Token)
    (represents : T.project v = ⟨4,T.centeredTrace⟩)
    (bound : ∀ N p x, ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ 1) :
    Tendsto (fun r => ‖T.traceTwo r - averagedTraceTwo T r‖) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [positive,(trace_norm_diverges P.nonfree).eventually (eventually_ge_atTop (M+1))] with r hr large
  have small := averaged_trace_bound P v represents bound hr
  have tri : ‖T.traceTwo r‖ ≤ ‖T.traceTwo r - averagedTraceTwo T r‖ + ‖averagedTraceTwo T r‖ := by
    calc
      ‖T.traceTwo r‖ = ‖T.traceTwo r - averagedTraceTwo T r + averagedTraceTwo T r‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

theorem phase_nontrivial {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (P : T.Properties order) (v : C.Token)
    (represents : T.project v = ⟨4,T.centeredTrace⟩)
    (bound : ∀ N p x, ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ 1) :
    Nontrivial T.Character := by
  by_contra falseHyp
  haveI : Subsingleton T.Character := not_nontrivial_iff_subsingleton.mp falseHyp
  haveI : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  have positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,large⟩ := (positive.and ((phase_difference_diverges P v represents bound).eventually
    (eventually_gt_atTop 0))).exists
  let a : Fin 2 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩
  have mix := P.reconstruction.mixture a (Hierarchy.timePair r) (timePair_separated hr)
  have same : (fun i => T.correlation (some i) a (Hierarchy.timePair r)) = fun _ => T.traceTwo r := by
    funext i
    rw [Subsingleton.elim i T.selected]
    rfl
  rw [same] at mix
  have equal : T.traceTwo r = averagedTraceTwo T r := by simpa only [integral_const,probReal_univ,one_smul] using mix
  rw [equal,sub_self,norm_zero] at large
  exact (lt_irrefl _ large)

end W9061591.WilsonShortDistance
