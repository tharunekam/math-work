import GenuinePhysicalHoleFourierMass
import FourDifferenceAffine

open Finset Classical OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators ComplexConjugate
namespace E138Regularity.PhysicalProbeSampling

/-- A common almost period of the template's large physical characters
retains a fixed proportion of its full additive energy at that shift. -/
theorem original_template_fourth_lower_on_period {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (t : ZMod p) (close : ∀ χ : AddChar (ZMod p) ℂ,
      (density D)^3/16≤originalSpectrum (OMA.AP4Counting.indicator D) χ → 3/4≤(χ t).re) :
    (41/64)*quadraticEnergy (OMA.AP4Counting.indicator D) ≤
      ∑ χ : AddChar (ZMod p) ℂ, (originalSpectrum (OMA.AP4Counting.indicator D) χ)^2*(χ t).re := by
  classical
  let z := originalSpectrum (OMA.AP4Counting.indicator D)
  let d := density D
  let J := quadraticEnergy (OMA.AP4Counting.indicator D)
  have dn : 0≤d := (density_bounds D).1
  have zn (χ : AddChar (ZMod p) ℂ) : 0≤z χ := Complex.normSq_nonneg _
  have total : (∑ χ : AddChar (ZMod p) ℂ, z χ)=d := indicator_fourier_mass D
  have energy : (∑ χ : AddChar (ZMod p) ℂ, (z χ)^2)=J := (quadraticEnergy_eq_fourier _).symm
  have trivial : z 0=d^2 := original_spectrum_zero _
  have lower : d^4≤J := by
    have single := Finset.single_le_sum (f:=fun χ => (z χ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : AddChar (ZMod p) ℂ))
    rw [trivial,energy] at single
    nlinarith only [single]
  have point (χ : AddChar (ZMod p) ℂ) : (3/4)*(z χ)^2-((7/64)*d^3)*z χ ≤ (z χ)^2*(χ t).re := by
    by_cases large : d^3/16≤z χ
    · have retain := mul_nonneg (sq_nonneg (z χ)) (sub_nonneg.mpr (close χ large))
      have spare := mul_nonneg (pow_nonneg dn 3) (zn χ)
      nlinarith only [retain,spare]
    · have lo := (character_real_bounds χ t).1
      have lowerProduct := mul_nonneg (sq_nonneg (z χ)) (by linarith only [lo] : 0≤(χ t).re+1)
      have tail := mul_le_mul_of_nonneg_right (le_of_not_ge large) (zn χ)
      nlinarith only [lowerProduct,tail]
  have sum := Finset.sum_le_sum (s:=univ) (fun χ _ => point χ)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,energy,total] at sum
  change (41/64)*J ≤ ∑ χ : AddChar (ZMod p) ℂ,(z χ)^2*(χ t).re
  nlinarith only [sum,lower]

/-- A template whose original removed sites have small additive energy
supplies an actual four-point representation at each of its Bohr periods.
The final witness belongs to the remaining physical row. -/
theorem genuine_period_survives_physical_holes {p : ℕ} [Fact p.Prime] (D A : Finset (ZMod p))
    (sub : A⊆D) (positive : 0<quadraticEnergy (OMA.AP4Counting.indicator D))
    (small : quadraticEnergy (OMA.AP4Counting.indicator (D \ A))≤
      quadraticEnergy (OMA.AP4Counting.indicator D)/4096)
    (t : ZMod p) (close : ∀ χ : AddChar (ZMod p) ℂ,
      (density D)^3/16≤originalSpectrum (OMA.AP4Counting.indicator D) χ → 3/4≤(χ t).re) :
    ∃ witness : FiberQuad (A : Set (ZMod p)), witness.input=t := by
  classical
  let J := quadraticEnergy (OMA.AP4Counting.indicator D)
  let z (S : Finset (ZMod p)) := originalSpectrum (OMA.AP4Counting.indicator S)
  let R (S : Finset (ZMod p)) := ∑ χ : AddChar (ZMod p) ℂ, (z S χ)^2*(χ t).re
  have fourth (S : Finset (ZMod p)) (χ : AddChar (ZMod p) ℂ) :
      (z S χ)^2=(trueRowAmplitude S χ)^4 := by
    simp only [z,originalSpectrum,trueRowAmplitude,Complex.normSq_eq_norm_sq,← pow_mul]
  have point (χ : AddChar (ZMod p) ℂ) :
      (z D χ)^2*(χ t).re-(z A χ)^2*(χ t).re ≤ |(trueRowAmplitude D χ)^4-(trueRowAmplitude A χ)^4| := by
    rw [← sub_mul,fourth,fourth]
    calc
      _ ≤ |((trueRowAmplitude D χ)^4-(trueRowAmplitude A χ)^4)*(χ t).re| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (abs_le.mpr (character_real_bounds χ t)) (abs_nonneg ((trueRowAmplitude D χ)^4-(trueRowAmplitude A χ)^4))
  have bound := Finset.sum_le_sum (s:=univ) (fun χ _ => point χ)
  rw [Finset.sum_sub_distrib] at bound
  have cost : R D-R A≤J/2 := bound.trans (true_template_hole_fourth_spectrum sub small)
  have signal : (41/64)*J≤R D := original_template_fourth_lower_on_period D t close
  by_contra miss
  have vanish := zero_weighted_fourfold_outside_original_support A
    (fun x => (OMA.AP4Counting.indicator A x : ℂ)) (fun x hx => by simp [OMA.AP4Counting.indicator,hx]) t miss
  have identity := original_correlation_fourier (OMA.AP4Counting.indicator A) t
  rw [vanish,Complex.zero_re] at identity
  change 0=R A at identity
  change 0<J at positive
  linarith only [positive,identity,signal,cost]

end E138Regularity.PhysicalProbeSampling
