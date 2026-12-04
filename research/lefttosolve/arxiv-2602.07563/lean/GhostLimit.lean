import GhostAggregate
import GhostClassifier

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostLimit

open WastlundGhostVolume WastlundGhostDisintegration
open WastlundGhostPartition WastlundGhostClassifier WastlundGhostAggregate

/-- Integral difference form of the pointwise stratum estimate. -/
theorem weightedError {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) (F : (ι → ℝ) → ℂ) (hF : Measurable F)
    (hb : ∀ x ∈ cube ι B, ‖F x‖ ≤ 1) :
    ‖(∫ x in cube ι B, weight h B outside x • F x) - (∫ x in cube ι B, F x)‖ ≤
      h * ((Fintype.card ι : ℝ) + outside) * B ^ (Fintype.card ι + 1) := by
  classical
  let μ := (volume : Measure (ι → ℝ)).restrict (cube ι B)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (cube ι B)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hm : ∀ᵐ x ∂μ, x ∈ cube ι B := ae_restrict_mem measurableSet_Icc
  have hi : Integrable F μ := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (hm.mono fun x hx => hb x hx)
  have hw : Measurable (weight (ι := ι) h B outside) := by unfold weight; fun_prop
  have hwi : Integrable ((weight h B outside) • F) μ := hi.bdd_smul 1 hw.aestronglyMeasurable (by
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs, weight, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    exact mul_nonneg hh (add_nonneg (Finset.sum_nonneg fun i _ => hx.1 i)
      (mul_nonneg (Nat.cast_nonneg _) hB)))
  change ‖(∫ x : ι → ℝ, ((weight (ι := ι) h B outside) • F) x ∂μ) - (∫ x, F x ∂μ)‖ ≤ _
  rw [← integral_sub hwi hi]
  change ‖∫ x in cube ι B, weight (ι := ι) h B outside x • F x - F x‖ ≤ _
  simpa only [sub_smul, one_smul] using stratum_error hh hB outside F hb

/- Quantitative small-rate expansion on the actual iid exponential ghost
board. The conditions say that the observable vanishes below degree d and
reads only the enabled coordinates on each exact-size stratum. -/
set_option maxHeartbeats 3000000 in
theorem expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {h B : ℝ} (hh : 0 < h)
    (hB : 0 ≤ B) (d : ℕ) (Y : (ι → ℝ) → ℂ) (hY : Measurable Y)
    (hb : ∀ x, ‖Y x‖ ≤ 1)
    (F : (S : Finset ι) → (S → ℝ) → ℂ)
    (hF : ∀ S, Measurable (F S)) (hbF : ∀ (S : Finset ι) x, x ∈ cube S B → ‖F S x‖ ≤ 1)
    (hsmall : ∀ x, (cheap B x).card < d → Y x = 0)
    (hread : ∀ (S : Finset ι), S.card = d → ∀ x, cheap B x = S →
      Y x = F S (fun i => x i)) :
    ‖(h ^ d)⁻¹ • (∫ x, Y x ∂law ι h) -
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ x in cube S B, F S x‖ ≤
      h * B ^ (d + 1) * ((Fintype.card ι : ℝ) * ((Fintype.card ι).choose d : ℝ) +
        ((Fintype.card ι).choose (d + 1) : ℝ)) := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let μ := law ι h
  let φ := cheap (ι := ι) B
  let R := {x | d+1 ≤ (φ x).card}
  let current (S : Finset ι) := ∫ x in {x | φ x = S}, Y x ∂μ
  let limit (S : Finset ι) := ∫ x in cube S B, F S x
  have hf : MeasurableClassifier φ := measurable_cheap B
  have hi : Integrable Y μ := (integrable_const (1:ℝ)).mono' hY.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  have hpartition := partition μ φ hf d Y hi hsmall
  have hrare : ‖∫ x in R, Y x ∂μ‖ ≤
      ((Fintype.card ι).choose (d+1) : ℝ) * (h*B)^(d+1) := by
    apply (remainder_norm_le μ φ d Y hb).trans
    change (law ι h).real {x | d+1 ≤ (cheap B x).card} ≤ _
    rw [rare_event_eq]
    exact many_cheap hh hB (d+1)
  have hs (S : Finset ι) (hd : S.card = d) :
      ‖(h ^ d)⁻¹ • current S - limit S‖ ≤ h * (Fintype.card ι : ℝ) * B ^ (d + 1) := by
    have hm : MeasurableSet {x | φ x = S} := @hf ({S} : Set (Finset ι)) trivial
    have hcur : current S = h^Fintype.card S • ∫ x in cube S B,
        weight h B (Fintype.card {i // i ∉ S}) x • F S x := by
      calc
        _ = ∫ x in {x | φ x = S}, F S (fun i => x i) ∂μ :=
          setIntegral_congr_fun hm (fun x hx => hread S hd x hx)
        _ = _ := by
          have hv := (setIntegral_congr_set (f := fun x : ι → ℝ => F S (fun i => x i))
            (fiber_ae_eq_split hh B S)).trans (splitStratum hh hB (fun i => i ∈ S) (F S))
          convert! hv using 1 <;> congr! 12 <;> exact Subsingleton.elim _ _
    have hcard : Fintype.card S = d := (Fintype.card_coe S).trans hd
    have hadd : Fintype.card S + Fintype.card {i // i ∉ S} = Fintype.card ι := by
      rw [Fintype.card_subtype_compl]
      have hle : Fintype.card S ≤ Fintype.card ι := Fintype.card_le_of_injective
        (fun x : S => (x : ι)) Subtype.val_injective
      omega
    have hadd' : (Fintype.card S : ℝ) + (Fintype.card {i // i ∉ S} : ℝ) =
        (Fintype.card ι : ℝ) := by exact_mod_cast hadd
    rw [hcur, hcard, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), one_smul]
    have hdadd : (d : ℝ) + (Fintype.card {i // i ∉ S} : ℝ) = (Fintype.card ι : ℝ) := by
      simpa only [hcard] using hadd'
    simpa only [hcard, hdadd, limit] using
      weightedError hh.le hB (Fintype.card {i // i ∉ S}) (F S) (hF S) (hbF S)
  change ‖(h ^ d)⁻¹ • (∫ x, Y x ∂μ) - ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, limit S‖ ≤ _
  rw [hpartition]
  apply scaled_total_error Finset.univ d hh current limit (∫ x in R, Y x ∂μ)
  · intro S hS
    simpa using hs S (Finset.mem_powersetCard.mp hS).2
  · simpa using hrare

end WastlundGhostLimit
