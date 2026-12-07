import WilsonJointPlaquette

namespace W9061591.WilsonFreeEnergy
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology BigOperators

theorem patch_escape_bound (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {O : Set g.image} (openO : IsOpen O) (oneO : 1 ∈ O)
    (outside : Oᶜ.Nonempty) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (l : ℕ+) (m : ℕ) (x : Fin m → Site l) (d : Fin m → Directions),
      κ * (wilsonLaw g l β haar).real
        {U | ∃ i, plaquette U (x i) (d i).val.1 (d i).val.2 ∉ O} ≤
      6 * ((m : ℝ) * averageAction l β haar) := by
  classical
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  obtain ⟨a,ha,minimum⟩ := openO.isClosed_compl.isCompact.exists_isMinOn outside (action_continuous g).continuousOn
  have notone : a ≠ 1 := fun h => ha (h ▸ oneO)
  let κ := action a
  have positive : 0 < κ := (WilsonRigidity.positive_action_iff a).mpr notone
  refine ⟨κ,positive,?_⟩
  intro β l m x d
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let bad := fun i : Fin m => {U : Configuration g l | plaquette U (x i) (d i).val.1 (d i).val.2 ∉ O}
  have single (i : Fin m) : κ * μ.real (bad i) ≤ 6 * averageAction l β haar := by
    let f := fun U : Configuration g l => action (plaquette U (x i) (d i).val.1 (d i).val.2)
    have hc : Continuous (fun U : Configuration g l => plaquette U (x i) (d i).val.1 (d i).val.2) := by
      dsimp [plaquette]
      fun_prop
    have hf : Integrable f μ :=
      ((action_continuous g).comp hc).integrable_of_hasCompactSupport isClosed_closure.isCompact
    have hs : bad i ⊆ {U | κ ≤ f U} := fun U hu => minimum hu
    calc
      κ * μ.real (bad i) ≤ κ * μ.real {U | κ ≤ f U} := mul_le_mul_of_nonneg_left (measureReal_mono hs) positive.le
      _ ≤ ∫ U, f U ∂μ := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun U => (WilsonNormalization.action_term_bounds _).1) hf _
      _ ≤ _ := plaquette_action_bound β haar (x i) (d i)
  have unionEq : {U : Configuration g l | ∃ i, plaquette U (x i) (d i).val.1 (d i).val.2 ∉ O} = ⋃ i, bad i := by
    ext U
    simp only [bad,mem_setOf_eq,mem_iUnion]
  calc
    _ = κ * μ.real (⋃ i, bad i) := by rw [unionEq]
    _ ≤ κ * ∑ i, μ.real (bad i) := mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le _) positive.le
    _ = ∑ i, κ * μ.real (bad i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Fin m, 6 * averageAction l β haar := Finset.sum_le_sum fun i _ => single i
    _ = _ := by simp; ring

theorem growing_patch_flatness (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {O : Set g.image} (openO : IsOpen O) (oneO : 1 ∈ O)
    (outside : Oᶜ.Nonempty) (β : ℕ → ℝ) (l : ℕ → ℕ+) (m : ℕ → ℕ)
    (x : (n : ℕ) → Fin (m n) → Site (l n)) (d : (n : ℕ) → Fin (m n) → Directions)
    (budget : Tendsto (fun n => (m n : ℝ) * averageAction (l n) (β n) haar) atTop (𝓝 0)) :
    Tendsto (fun n => (wilsonLaw g (l n) (β n) haar).real
      {U | ∃ i, plaquette U (x n i) (d n i).val.1 (d n i).val.2 ∉ O}) atTop (𝓝 0) := by
  obtain ⟨κ,positive,cap⟩ := patch_escape_bound g haar openO oneO outside
  have bound (n : ℕ) : (wilsonLaw g (l n) (β n) haar).real
      {U | ∃ i, plaquette U (x n i) (d n i).val.1 (d n i).val.2 ∉ O} ≤
      (6 * ((m n : ℝ) * averageAction (l n) (β n) haar)) / κ := by
    apply (le_div_iff₀ positive).mpr
    rw [mul_comm _ κ]
    exact cap (β n) (l n) (m n) (x n) (d n)
  exact squeeze_zero (fun _ => measureReal_nonneg) bound
    (by simpa only [mul_zero,zero_div] using (budget.const_mul 6).div_const κ)

end W9061591.WilsonFreeEnergy
