import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostVolume

/-- Scaled density on a stratum with exactly the displayed cheap coordinates.
The other `outside` exponential clocks exceeded the cutoff. -/
def weight {ι : Type*} [Fintype ι] (h B : ℝ) (outside : ℕ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(h * ((∑ i, x i) + outside * B)))

abbrev cube (ι : Type*) (B : ℝ) : Set (ι → ℝ) :=
  Icc (fun _ => 0) (fun _ => B)

theorem weight_error {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) {x : ι → ℝ} (hx : x ∈ cube ι B) :
    |weight h B outside x - 1| ≤ h * ((Fintype.card ι : ℝ) + outside) * B := by
  classical
  have hlo : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
  have hhi : ∑ i, x i ≤ (Fintype.card ι : ℝ) * B := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => hx.2 i))
  have hpos : 0 ≤ h * ((∑ i, x i) + outside * B) := by positivity
  have hexp := Real.add_one_le_exp (-(h * ((∑ i, x i) + outside * B)))
  have hup := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)
  unfold weight
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  calc
    _ ≤ h * ((∑ i, x i) + outside * B) := by linarith
    _ ≤ h * (((Fintype.card ι : ℝ) * B) + outside * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hhi (le_refl _)) hh
    _ = _ := by ring

/-- Bochner error integral on one fixed stratum; valid for complex-valued
statistics, including the empty stratum. -/
theorem stratum_error {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) (Y : (ι → ℝ) → ℂ) (hY : ∀ x ∈ cube ι B, ‖Y x‖ ≤ 1) :
    ‖∫ x in cube ι B, (weight h B outside x - 1) • Y x‖ ≤
      h * ((Fintype.card ι : ℝ) + outside) * B ^ (Fintype.card ι + 1) := by
  classical
  have hvol : (volume : Measure (ι → ℝ)).real (cube ι B) = B ^ Fintype.card ι := by
    change (volume (Icc (fun _ : ι => (0 : ℝ)) (fun _ => B))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hB)]
    simp
  have hfin : (volume : Measure (ι → ℝ)) (cube ι B) < ⊤ :=
    isCompact_Icc.measure_lt_top
  calc
    _ ≤ (h * ((Fintype.card ι : ℝ) + outside) * B) * volume.real (cube ι B) := by
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hY x hx) (abs_nonneg _)).trans
        (by simpa using weight_error hh hB outside hx)
    _ = _ := by rw [hvol, pow_succ]; ring

/-- The probability of one cheap clock is at most rate times cutoff. -/
theorem cheap_axis {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    (expMeasure h).real (Iic B) ≤ h * B := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  rw [← cdf_eq_real, cdf_expMeasure_eq hh, if_pos hB]
  linarith [Real.add_one_le_exp (-(h*B))]

/-- A chosen set of independent clocks must all be cheap. -/
theorem cheap_subset {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (S : Finset ι) :
    (Measure.pi (fun _ : ι => expMeasure h)).real ((S : Set ι).pi fun _ => Iic B) ≤
      (h*B) ^ S.card := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  rw [measureReal_def, Measure.pi_pi_finset]
  simp only [Finset.prod_const, ENNReal.toReal_pow]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  exact cheap_axis hh hB

/-- Union over exact-size witnesses. Taking `r=d+1` controls the omitted
strata without requiring disjointness; taking `r>card ι` gives zero. -/
theorem many_cheap {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (r : ℕ) :
    (Measure.pi (fun _ : ι => expMeasure h)).real
      (⋃ S ∈ (Finset.univ : Finset ι).powersetCard r, (S : Set ι).pi fun _ => Iic B) ≤
      (Nat.choose (Fintype.card ι) r : ℝ) * (h*B)^r := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset ι).powersetCard r,
      (Measure.pi (fun _ : ι => expMeasure h)).real ((S : Set ι).pi fun _ => Iic B) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset ι).powersetCard r, (h*B)^r := by
      apply Finset.sum_le_sum
      intro S hS
      simpa only [(Finset.mem_powersetCard.mp hS).2] using cheap_subset hh hB S
    _ = _ := by simp [Finset.card_powersetCard]

end WastlundGhostVolume
