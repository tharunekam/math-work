import WilsonBareConcentration
import WilsonSiteTranslations
import WilsonRigidity

/-!
# A directly observed plaquette becomes flat at high coupling

Translation invariance turns control of mean action density into control
at each site, for every one of the six plaquette orientations. Compactness
and unitary trace rigidity then turn this into convergence to the identity
in probability, uniformly in the volume and in the observation site.
-/

namespace W9061591.WilsonFreeEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology BigOperators

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

private theorem plaq_integrable {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (d : Directions) :
    Integrable (fun U => action (plaquette U x d.val.1 d.val.2)) (wilsonLaw g l β haar) := by
  have := image_sc g
  have := WilsonHaar.compact_image g
  have := WilsonNormalization.law_probability (l := l) β haar
  have hc : Continuous (fun U : Configuration g l => plaquette U x d.val.1 d.val.2) := by
    dsimp [plaquette]; fun_prop
  exact ((action_continuous g).comp hc).integrable_of_hasCompactSupport isClosed_closure.isCompact

theorem plaquette_action_bound {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (d : Directions) :
    (∫ U, action (plaquette U x d.val.1 d.val.2) ∂wilsonLaw g l β haar) ≤ 6 * averageAction l β haar := by
  classical
  have := image_sc g
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let w := fun (y : Site l) (e : Directions) (U : Configuration g l) => action (plaquette U y e.val.1 e.val.2)
  have hw (y : Site l) (e : Directions) : Integrable (w y e) μ := plaq_integrable β haar y e
  have hE : Integrable (wilsonEnergy (g := g) (l := l)) μ :=
    WilsonNormalization.energy_continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have each (U : Configuration g l) : (∑ y, w y d U) ≤ wilsonEnergy U := by
    rw [wilsonEnergy,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro y _
    exact Finset.single_le_sum (f := fun e : Directions => w y e U)
      (fun e _ => (WilsonNormalization.action_term_bounds _).1) (Finset.mem_univ d)
  have same (y : Site l) : (∫ U, w y d U ∂μ) = ∫ U, w x d U ∂μ :=
    WilsonTranslations.site_integral_eq β haar action y x d.val.1 d.val.2
  let V : ℝ := Fintype.card (Site l)
  have hV : 0 < V := by dsimp [V]; positivity
  have bound : V * (∫ U, w x d U ∂μ) ≤ ∫ U, wilsonEnergy U ∂μ := by
    calc
      _ = ∑ y : Site l, ∫ U, w y d U ∂μ := by simp_rw [same]; simp [V]
      _ = ∫ U, ∑ y : Site l, w y d U ∂μ := (integral_finsetSum _ (fun y _ => hw y d)).symm
      _ ≤ _ := integral_mono (integrable_finsetSum _ fun y _ => hw y d) hE each
  have dirs : Fintype.card Directions = 6 := by decide +kernel
  have num : (Fintype.card (Site l × Directions) : ℝ) = V*6 := by
    simp only [V,Fintype.card_prod,dirs,Nat.cast_mul,Nat.cast_ofNat]
  change (∫ U, w x d U ∂μ) ≤ 6*((∫ U, wilsonEnergy U ∂μ)/_)
  rw [num,← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hV (by norm_num))).mpr
  linarith only [bound]

theorem eventually_flat_plaquette (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {O : Set g.image}
    (openO : IsOpen O) (oneO : 1 ∈ O) {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ (l : ℕ+) (x : Site l) (d : Directions),
      (wilsonLaw g l β haar).real {U | plaquette U x d.val.1 d.val.2 ∉ O} < δ := by
  have := WilsonHaar.compact_image g
  by_cases full : O = univ
  · refine ⟨0,fun β _ l x d => ?_⟩
    simpa only [full,mem_univ,not_true_eq_false,Set.ofPred_false,measureReal_empty] using pos
  have ne : Oᶜ.Nonempty := by
    by_contra he
    apply full
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    exact he ⟨a,ha⟩
  obtain ⟨a,ha,minimum⟩ := openO.isClosed_compl.isCompact.exists_isMinOn ne (action_continuous g).continuousOn
  have notone : a ≠ 1 := fun h => ha (h ▸ oneO)
  have minpos : 0 < action a := (WilsonRigidity.positive_action_iff a).mpr notone
  obtain ⟨B,hB⟩ := eventually_small_average g haar (show 0 < action a*δ/6 by positivity)
  refine ⟨B,?_⟩
  intro β hβ l x d
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let F := fun U : Configuration g l => action (plaquette U x d.val.1 d.val.2)
  have sub : {U | plaquette U x d.val.1 d.val.2 ∉ O} ⊆ {U | action a ≤ F U} := fun U hu => minimum hu
  have hmark : action a * μ.real {U | action a ≤ F U} ≤ ∫ U, F U ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun U => (WilsonNormalization.action_term_bounds _).1) (plaq_integrable β haar x d) _
  have hsmall := hB β hβ l
  have hmean := plaquette_action_bound β haar x d
  have htotal : action a * μ.real {U | plaquette U x d.val.1 d.val.2 ∉ O} ≤
      6*averageAction l β haar :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono sub) minpos.le).trans hmark).trans hmean
  apply (mul_lt_mul_iff_right₀ minpos).mp
  linarith only [hsmall,htotal]

end W9061591.WilsonFreeEnergy
