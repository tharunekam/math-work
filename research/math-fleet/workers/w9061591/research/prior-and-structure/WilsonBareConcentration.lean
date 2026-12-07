import WilsonPartitionLower

/-!
# Uniform concentration of the bare action density at large coupling

The number of links per site is four and the number of unoriented positive
plaquettes per site is six. These factors remove all dependence on the
volume from the partition-function bound. No rate in the continuum mesh
or in the Haar probability of the identity neighborhood is imposed.
-/

namespace W9061591.WilsonFreeEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology

noncomputable def averageAction {g : GaugeGroup} (l : ℕ+) (β : ℝ) (haar : Measure g.image) : ℝ :=
  (∫ U, wilsonEnergy U ∂wilsonLaw g l β haar) / (Fintype.card (Site l × Directions) : ℝ)

private theorem directions_card : Fintype.card Directions = 6 := by decide +kernel

theorem averageAction_nonneg {g : GaugeGroup} (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    0 ≤ averageAction l β haar := by
  apply div_nonneg
  · exact integral_nonneg (fun U => (WilsonNormalization.energy_bounds U).1)
  · positivity

theorem mean_action_bound (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ+) (β : ℝ), 0 ≤ β →
      β * averageAction l β haar ≤ β*ε+C := by
  obtain ⟨b,hb,hb1,lower⟩ := partition_lower_bound g haar hε
  let C := -(2/3 : ℝ) * Real.log b
  have log_nonpos := Real.log_nonpos hb.le hb1
  refine ⟨C,mul_nonneg_of_nonpos_of_nonpos (by norm_num) log_nonpos,?_⟩
  intro l β hβ
  let P : ℝ := Fintype.card (Site l × Directions)
  let E := Fintype.card (Site l × Axis)
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior
  have hP : 0 < P := by
    dsimp [P]
    rw [Fintype.card_prod,directions_card]
    positivity
  have proportion : (E : ℝ) = (2 / 3 : ℝ) * P := by
    simp only [E,P,Fintype.card_prod,directions_card,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hp : 0 < b^E * Real.exp (-β * (P*ε)) := mul_pos (pow_pos hb _) (Real.exp_pos _)
  have bound : b^E * Real.exp (-β*(P*ε)) ≤ Z := lower l β hβ
  have hl := Real.log_le_log hp bound
  rw [Real.log_mul (pow_ne_zero _ hb.ne') (Real.exp_pos _).ne', Real.log_pow,Real.log_exp,proportion] at hl
  have jensen : β * (∫ U, wilsonEnergy U ∂wilsonLaw g l β haar) ≤ -Real.log Z :=
    energy_le_free_energy β haar
  change β * ((∫ U, wilsonEnergy U ∂wilsonLaw g l β haar)/P) ≤ β*ε + C
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hP).mpr
  dsimp [C]
  linarith only [jensen,hl]

theorem eventually_small_average (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ l : ℕ+, averageAction l β haar < δ := by
  obtain ⟨C,hC,bound⟩ := mean_action_bound g haar (half_pos hδ)
  refine ⟨1+2*C/δ,?_⟩
  intro β hβ l
  have quotient : 0 ≤ 2*C/δ := by positivity
  have positive : 0 < β := by linarith
  have left : 2*C/δ < β := by linarith
  have strength := (div_lt_iff₀ hδ).mp left
  have est := bound l β positive.le
  apply (mul_lt_mul_iff_right₀ positive).mp
  linarith only [est,strength]

theorem mean_action_tendsTo_zero {ι : Type*} {F : Filter ι} (g : GaugeGroup)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar]
    (sizes : ι → ℕ+) {β : ι → ℝ} (growth : Tendsto β F atTop) :
    Tendsto (fun j => averageAction (sizes j) (β j) haar) F (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j => ha.trans_le (averageAction_nonneg (sizes j) (β j) haar))
  · intro δ hδ
    obtain ⟨B,hB⟩ := eventually_small_average g haar hδ
    filter_upwards [growth.eventually (eventually_ge_atTop B)] with j hj
    exact hB _ hj _

end W9061591.WilsonFreeEnergy
