import WilsonQuantizedAction
import WilsonBareConcentration

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

private theorem cell_partition {g : GaugeGroup} (haar : Measure g.image)
    [IsProbabilityMeasure haar] (B : Set g.image) (measB : MeasurableSet B) {ε : ℝ}
    (localBound : ∀ a b c d : g.image, a ∈ B → b ∈ B → c ∈ B → d ∈ B →
      action (a*(b*(c⁻¹*d⁻¹))) ≤ ε) (l : ℕ+) (β : ℝ) (hβ : 0 ≤ β) :
    (haar.real B)^Fintype.card (Site l × Axis) *
      Real.exp (-β*(Fintype.card (Site l × Directions)*ε)) ≤
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
        ∂Measure.pi (fun _ : Site l × Axis => haar) := by
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let S : Set (Configuration g l) := univ.pi (fun _ => B)
  have hS : MeasurableSet S := MeasurableSet.pi countable_univ (fun _ _ => measB)
  have cardS : μ.real S = (haar.real B) ^ Fintype.card (Site l × Axis) := by
    simp [measureReal_def,μ,S,Measure.pi_pi]
  let P : ℝ := Fintype.card (Site l × Directions)
  have hw (U : Configuration g l) (hU : U ∈ S) : wilsonEnergy U ≤ P*ε := by
    calc
      _ ≤ ∑ _ : Site l × Directions, ε := by
        apply Finset.sum_le_sum
        intro t _
        exact localBound _ _ _ _ (hU _ (mem_univ _)) (hU _ (mem_univ _))
          (hU _ (mem_univ _)) (hU _ (mem_univ _))
      _ = _ := by simp [P]
  let w := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hi : Integrable w μ := WilsonNormalization.boltzmann_integrable β μ
  have low : ∀ U ∈ S, Real.exp (-β*(P*ε)) ≤ w U := fun U hU =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hw U hU) (neg_nonpos.mpr hβ))
  calc
    _ = ∫ _U in S, Real.exp (-β*(P*ε)) ∂μ := by rw [setIntegral_const,cardS,smul_eq_mul]
    _ ≤ ∫ U in S, w U ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hS low
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem quantized_partition (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (M : ℕ) (hm : 0 < M) (l : ℕ+) (β : ℝ) (hβ : 0 ≤ β) :
    (1/(Fintype.card (Code g M):ℝ))^Fintype.card (Site l × Axis) *
      Real.exp (-β*(Fintype.card (Site l × Directions)*(4*((g.n+1 : ℕ):ℝ)/(M:ℝ)))) ≤
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
        ∂Measure.pi (fun _ : Site l × Axis => haar) := by
  classical
  obtain ⟨c,hc⟩ := heavy_cell haar (code (g := g) M)
  let B : Set g.image := code M ⁻¹' {c}
  have measB : MeasurableSet B := (code_measurable g M) (measurableSet_singleton _)
  have localBound (a b u d : g.image) (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ B) (hd : d ∈ B) :
      action (a*(b*(u⁻¹*d⁻¹))) ≤ 4*((g.n+1 : ℕ):ℝ)/(M:ℝ) := by
    change code M a = c at ha
    change code M b = c at hb
    change code M u = c at hu
    change code M d = c at hd
    exact common_cell_action hm _ _ _ _ (hb.trans hu.symm) (ha.trans hd.symm)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _)
    (Real.exp_pos _).le).trans (cell_partition haar B measB localBound l β hβ)

private theorem dirs : Fintype.card Directions = 6 := by decide +kernel

theorem quantized_mean (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (M : ℕ) (hm : 0 < M) (l : ℕ+) (β : ℝ) (hβ : 0 ≤ β) :
    β*averageAction l β haar ≤ β*(4*((g.n+1:ℕ):ℝ)/(M:ℝ)) +
      (4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (2*(M:ℝ)+1) := by
  let b : ℝ := 1/(Fintype.card (Code g M):ℝ)
  let ε : ℝ := 4*((g.n+1:ℕ):ℝ)/(M:ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have lb : Real.log b = -(2*((g.n+1:ℕ):ℝ)^2)*Real.log (2*(M:ℝ)+1) := by
    change Real.log (1 / ((Fintype.card (Code g M) : ℕ) : ℝ)) = _
    rw [code_card g M, Nat.cast_pow, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  let P : ℝ := Fintype.card (Site l × Directions)
  let E := Fintype.card (Site l × Axis)
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior
  have hP : 0 < P := by
    dsimp [P]
    rw [Fintype.card_prod,dirs]
    positivity
  have proportion : (E : ℝ) = (2 / 3 : ℝ) * P := by
    simp only [E,P,Fintype.card_prod,dirs,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hp : 0 < b^E * Real.exp (-β * (P*ε)) := mul_pos (pow_pos hb _) (Real.exp_pos _)
  have bound : b^E * Real.exp (-β*(P*ε)) ≤ Z := quantized_partition g haar M hm l β hβ
  have hl := Real.log_le_log hp bound
  rw [Real.log_mul (pow_ne_zero _ hb.ne') (Real.exp_pos _).ne', Real.log_pow,Real.log_exp,proportion] at hl
  have jensen : β * (∫ U, wilsonEnergy U ∂wilsonLaw g l β haar) ≤ -Real.log Z :=
    energy_le_free_energy β haar
  change β * ((∫ U, wilsonEnergy U ∂wilsonLaw g l β haar)/P) ≤ β*ε + (4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (2*(M:ℝ)+1)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hP).mpr
  rw [lb] at hl
  linarith only [jensen,hl]

end W9061591.WilsonQuantization
