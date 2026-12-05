import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

/-!
# Signs of the factors in the registered number-field BSD period

The formulas here unfold the exact period in the WP statement. Tau Ceti's
MinimalModel/DiscriminantIdeal.lean, blob a02e002b5d40a2f34e9917e7c61baec75bdb0035,
proves nonvanishing for its minimal discriminant ideal. Its AdicCompletion.lean,
blob 003040fc1be2e1bf0d28f172c809b1fd0b739012, proves the completion
comparison. Its RealPeriod/Basic.lean, blob 799976b1842c5dc143f501cd90eb1f8117143169,
proves positivity for its real period. All three references are from
TauCetiProject/TauCeti at 4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc.
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign

open WeierstrassCurve NumberField IsDedekindDomain MeasureTheory
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- The ideal called `minDisc` inside the registered period. -/
def finiteDiscriminantIdeal (E : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    let V := v.adicCompletion K
    let R := v.adicCompletionIntegers K
    let d := ((E⁄V).minimal R).Δ
    v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation V d)).toNat

def discriminantCorrection (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / (finiteDiscriminantIdeal E).absNorm) ^ (1 / 12 : ℝ)

def archimedeanFactor (E : WeierstrassCurve K) (v : InfinitePlace K) : ℝ :=
  if h : v.IsReal then
    let W := E.map (InfinitePlace.embedding_of_isReal h)
    2 * ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  else
    let W := E.map v.embedding
    4 * ∫ x : ℂ, ‖W.Ψ₂Sq.eval x‖⁻¹

theorem period_eq_correction_mul (E : WeierstrassCurve K) :
    period E = discriminantCorrection E * ∏ v : InfinitePlace K, archimedeanFactor E v := rfl

theorem finiteDiscriminantIdeal_ne_bot (E : WeierstrassCurve K) :
    finiteDiscriminantIdeal E ≠ ⊥ := by
  unfold finiteDiscriminantIdeal
  apply finprod_ne_zero
  intro v
  exact pow_ne_zero _ v.ne_bot

theorem finiteDiscriminantIdeal_absNorm_pos (E : WeierstrassCurve K) :
    0 < (finiteDiscriminantIdeal E).absNorm := by
  exact Nat.pos_of_ne_zero fun h ↦ finiteDiscriminantIdeal_ne_bot E (Ideal.absNorm_eq_zero_iff.mp h)

theorem discriminantCorrection_nonneg (E : WeierstrassCurve K) : 0 ≤ discriminantCorrection E :=
  Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) _

theorem discriminantCorrection_pos (E : WeierstrassCurve K) [E.IsElliptic] :
    0 < discriminantCorrection E := by
  unfold discriminantCorrection
  apply Real.rpow_pos_of_pos
  apply div_pos
  · apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr E.isUnit_Δ.ne_zero : Algebra.norm ℚ E.Δ ≠ 0)
  · exact_mod_cast finiteDiscriminantIdeal_absNorm_pos E

theorem archimedeanFactor_nonneg (E : WeierstrassCurve K) (v : InfinitePlace K) :
    0 ≤ archimedeanFactor E v := by
  unfold archimedeanFactor
  split
  · exact mul_nonneg (by norm_num)
      (integral_nonneg fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  · exact mul_nonneg (by norm_num)
      (integral_nonneg fun x ↦ inv_nonneg.mpr (norm_nonneg _))

theorem period_nonneg (E : WeierstrassCurve K) : 0 ≤ period E := by
  rw [period_eq_correction_mul]
  exact mul_nonneg (discriminantCorrection_nonneg E)
    (Finset.prod_nonneg fun v _ ↦ archimedeanFactor_nonneg E v)

theorem period_pos_iff (E : WeierstrassCurve K) [E.IsElliptic] :
    0 < period E ↔ ∀ v : InfinitePlace K, 0 < archimedeanFactor E v := by
  rw [period_eq_correction_mul, mul_pos_iff_of_pos_left (discriminantCorrection_pos E)]
  constructor
  · intro h v
    apply lt_of_le_of_ne (archimedeanFactor_nonneg E v)
    intro hv
    exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ v) hv.symm)
  · intro h
    exact Finset.prod_pos fun v _ ↦ h v

end
end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.finiteDiscriminantIdeal_ne_bot
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.finiteDiscriminantIdeal_absNorm_pos
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.discriminantCorrection_pos
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.archimedeanFactor_nonneg
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.period_nonneg
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.period_pos_iff
