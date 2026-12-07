import WilsonPhaseObstruction
import WilsonScalarRelabel
import WilsonBareTraceConvergence

namespace W9061591.WilsonShortDistance
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonRescaling MeasureTheory Filter
open scoped BigOperators Topology

theorem bounded_moments_bound_average {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (P : T.Properties order) (v : C.Token)
    (represents : T.project v = ⟨4,T.centeredTrace⟩) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ N p x, ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ B)
    {r : ℝ} (hr : 0 < r) : ‖averagedTraceTwo T r‖ ≤ (B+1)^2 := by
  let w : ℂ := (((B+1)⁻¹ : ℝ) : ℂ)
  let v₂ := fun _ : Fin 2 => v
  have pos : 0 < B+1 := by linarith
  have normw : ‖w‖ = (B+1)⁻¹ := by
    change ‖(((B+1)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  have factor : (B+1)⁻¹^2*B ≤ 1 := by
    rw [inv_pow,← div_eq_inv_mul]
    exact (div_le_one (sq_pos_of_pos pos)).mpr (by nlinarith [sq_nonneg B])
  have cv := WilsonRescaling.converges P.wilson id (fun _ => w)
  have contracted (N p : ℕ) (x : Fin 2 → Site (C.period p*C.denominator N)) :
      ‖(relabel C C.Token id (fun _ => w)).finiteMoment N p v₂ x‖ ≤ 1 := by
    rw [moment]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow,normw]
    exact (mul_le_mul_of_nonneg_left (bound N p x) (sq_nonneg ((B+1)⁻¹))).trans factor
  have sm : ContinuousOn
      (fun x => (∏ i : Fin 2, (fun _ : C.Token => w) (v₂ i)) *
        T.correlation none (T.project ∘ (id ∘ v₂)) x) (WilsonFamily.separated 2) :=
    continuousOn_const.mul (P.reconstruction.smooth none _).continuousOn
  have weak := WilsonKernel.smooth_Wilson_limit_bound cv v₂ sm contracted (timePair_separated hr)
  have small : (B+1)⁻¹^2*‖averagedTraceTwo T r‖ ≤ 1 := by
    simpa only [v₂,Function.comp_def,id_eq,represents,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,norm_mul,norm_pow,normw,averagedTraceTwo] using weak
  rw [inv_pow,← div_eq_inv_mul] at small
  exact (div_le_one (sq_pos_of_pos pos)).mp small

theorem bounded_moments_force_phase_growth {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (P : T.Properties order) (v : C.Token)
    (represents : T.project v = ⟨4,T.centeredTrace⟩) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ N p x, ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ B) :
    Tendsto (fun r => ‖T.traceTwo r - averagedTraceTwo T r‖) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [positive,(trace_norm_diverges P.nonfree).eventually
    (eventually_ge_atTop (M+(B+1)^2))] with r hr large
  have small := bounded_moments_bound_average P v represents B hB bound hr
  have tri := norm_add_le (T.traceTwo r-averagedTraceTwo T r) (averagedTraceTwo T r)
  rw [sub_add_cancel] at tri
  linarith

theorem singleton_requires_unbounded_moments {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} [Subsingleton T.Character] {order : ℕ → ℕ} (P : T.Properties order)
    (v : C.Token) (represents : T.project v = ⟨4,T.centeredTrace⟩) (M : ℝ) :
    ∃ N p : ℕ, ∃ x : Fin 2 → Site (C.period p*C.denominator N),
      M < ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ := by
  by_contra! no
  let B := max M 0
  have positive : 0 ≤ B := le_max_right _ _
  have bound (N p x) : ‖C.finiteMoment N p (fun _ : Fin 2 => v) x‖ ≤ B :=
    (no N p x).trans (le_max_left _ _)
  have growth := bounded_moments_force_phase_growth P v represents B positive bound
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,large⟩ := (pos.and (growth.eventually (eventually_gt_atTop 0))).exists
  rw [averagedTrace_eq_of_subsingleton P.reconstruction hr,sub_self,norm_zero] at large
  exact (lt_irrefl _ large)

end W9061591.WilsonShortDistance

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonRescaling MeasureTheory
open scoped BigOperators

theorem complex_weighted_bare_convergence (g : GaugeGroup) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ labels : C.Token ≃ ℂ × Directions, C.Converges id
        (fun v _ => ∏ i, (labels (v i)).1) := by
  let C := bareTraceFamily g s haar
  let E := ℂ × Directions
  let l : E → C.Token := Prod.snd
  let w : E → ℂ := Prod.fst
  refine ⟨relabel C E l w,WilsonRescaling.regular (bareTraceRegular g s hs haar) l w,
    Equiv.refl E,?_⟩
  change (relabel (bareTraceFamily g s haar) E l w).Converges id (fun v _ => ∏ i, w (v i))
  simpa only [mul_one] using WilsonRescaling.converges (bareTraceConverges g s hs haar) l w

end W9061591.WilsonUV
