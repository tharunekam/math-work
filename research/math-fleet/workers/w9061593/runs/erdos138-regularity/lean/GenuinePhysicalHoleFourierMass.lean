import WeightedOriginalFourierSupport
import TotalTemplateFourthSpectrumChange

open Finset Classical OMA.AP4Counting
open scoped BigOperators ComplexConjugate
namespace E138Regularity.PhysicalProbeSampling

noncomputable def trueRowAmplitude {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (χ : AddChar (ZMod p) ℂ) : ℝ :=
  ‖fourierCoeff (fun x => (OMA.AP4Counting.indicator S x : ℂ)) χ‖

theorem true_row_fourth_mass {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    (∑ χ : AddChar (ZMod p) ℂ, (trueRowAmplitude S χ)^4)=
      quadraticEnergy (OMA.AP4Counting.indicator S) := by
  rw [quadraticEnergy_eq_fourier]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [trueRowAmplitude,Complex.normSq_eq_norm_sq,← pow_mul]

theorem true_row_fourth_mass_mono {p : ℕ} [Fact p.Prime] {A D : Finset (ZMod p)} (sub : A⊆D) :
    quadraticEnergy (OMA.AP4Counting.indicator A) ≤ quadraticEnergy (OMA.AP4Counting.indicator D) := by
  classical
  let a := OMA.AP4Counting.indicator A
  let d := OMA.AP4Counting.indicator D
  have an (x : ZMod p) : 0≤a x := (indicator_bounds A x).1
  have dn (x : ZMod p) : 0≤d x := (indicator_bounds D x).1
  have mono (x : ZMod p) : a x≤d x := by
    by_cases ha : x∈A
    · simp [a,d,OMA.AP4Counting.indicator,ha,sub ha]
    · simpa only [a,OMA.AP4Counting.indicator,if_neg ha] using dn x
  have four (x y z w : ZMod p) : a x*a y*a z*a w≤d x*d y*d z*d w := by
    have pair := mul_le_mul (mono x) (mono y) (an y) (dn x)
    have triple := mul_le_mul pair (mono z) (an z) (mul_nonneg (dn x) (dn y))
    exact mul_le_mul triple (mono w) (an w) (mul_nonneg (mul_nonneg (dn x) (dn y)) (dn z))
  unfold quadraticEnergy
  exact Finset.expect_le_expect (fun t _ => four t.1 (t.1+t.2.1) (t.1+t.2.2) (t.1+t.2.1+t.2.2))

theorem true_hole_reverse_triangle {p : ℕ} [Fact p.Prime] {A D : Finset (ZMod p)}
    (sub : A⊆D) (χ : AddChar (ZMod p) ℂ) :
    |trueRowAmplitude D χ-trueRowAmplitude A χ|≤trueRowAmplitude (D \ A) χ := by
  classical
  let coeff (X : Finset (ZMod p)) := fourierCoeff (fun x => (OMA.AP4Counting.indicator X x : ℂ)) χ
  have parts (x : ZMod p) : OMA.AP4Counting.indicator D x =
      OMA.AP4Counting.indicator A x+OMA.AP4Counting.indicator (D \ A) x := by
    by_cases ha : x∈A
    · simp [OMA.AP4Counting.indicator,ha,sub ha]
    · by_cases hd : x∈D <;> simp [OMA.AP4Counting.indicator,ha,hd]
  have addition : coeff D=coeff A+coeff (D \ A) := by
    dsimp only [coeff,fourierCoeff]
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro x _
    rw [parts,Complex.ofReal_add,mul_add]
  have point := abs_norm_sub_norm_le (coeff D) (coeff A)
  change |‖coeff D‖-‖coeff A‖|≤‖coeff (D \ A)‖
  have loss : coeff D-coeff A=coeff (D \ A) := by rw [addition]; abel
  rwa [loss] at point

/-- An energy-small genuine deletion changes the full absolute fourth
Fourier spectrum of the physical template by at most half its energy. -/
theorem true_template_hole_fourth_spectrum {p : ℕ} [Fact p.Prime] {A D : Finset (ZMod p)}
    (sub : A⊆D) (small : quadraticEnergy (OMA.AP4Counting.indicator (D \ A))≤
      quadraticEnergy (OMA.AP4Counting.indicator D)/4096) :
    (∑ χ : AddChar (ZMod p) ℂ, |(trueRowAmplitude D χ)^4-(trueRowAmplitude A χ)^4|) ≤
      quadraticEnergy (OMA.AP4Counting.indicator D)/2 := by
  classical
  let J := quadraticEnergy (OMA.AP4Counting.indicator D)
  have jp : 0≤J := by
    rw [show J=∑ χ : AddChar (ZMod p) ℂ, (trueRowAmplitude D χ)^4 from (true_row_fourth_mass D).symm]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  apply total_template_fourth_spectrum_change univ (trueRowAmplitude D) (trueRowAmplitude A)
    (trueRowAmplitude (D \ A)) J jp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun χ _ => true_hole_reverse_triangle sub χ)
  · rwa [true_row_fourth_mass]
  · exact (true_row_fourth_mass D).le
  · rw [true_row_fourth_mass]
    exact true_row_fourth_mass_mono sub

end E138Regularity.PhysicalProbeSampling
