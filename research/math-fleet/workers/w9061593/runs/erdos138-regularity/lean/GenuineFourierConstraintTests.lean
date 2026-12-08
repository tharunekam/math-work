import OriginalTransverseFourierAlgebra
import OriginalBandTriangle

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

theorem original_fourier_algebra_scale {G : Type*} [Fintype G] [AddCommGroup G]
    (c : ℂ) (f : G → ℂ) :
    physicalFourierAlgebra (fun x => c*f x)=‖c‖*physicalFourierAlgebra f := by
  simp only [physicalFourierAlgebra,fourierCoeff_mul,norm_mul,mul_sum]

theorem original_autocorrelation_algebra_at_zero {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) : physicalFourierAlgebra (complexCorrelation f)=(complexCorrelation f 0).re := by
  classical
  conv_rhs => rw [←fourier_expansion (complexCorrelation f) 0]
  simp only [physicalFourierAlgebra,fourierCoeff_correlation_normSq,AddChar.map_zero_eq_one,
    mul_one,Complex.re_sum,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _)]

/-- The genuine finite scalar acceptance window is a positive definite
function normalized at zero, with exactly unit Fourier algebra norm. -/
theorem genuine_band_fourier_algebra {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (I : Finset G) (hit : I.Nonempty) :
    physicalFourierAlgebra (fun x => (bandTriangle I x:ℂ))=1 := by
  classical
  let f (t : G) : ℂ := if t ∈ I then 1 else 0
  let c : ℝ := (Fintype.card G:ℝ)/I.card
  have gc : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ic : (I.card:ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hit
  have ip : (I.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hit
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have trace (x : G) : (∑ t : G, conj (f t)*f (t+x))=
      ∑ t ∈ I, if t-x ∈ I then (1:ℂ) else 0 := by
    calc
      _ = ∑ t : G, if t+x ∈ I then (if (t+x)-x ∈ I then (1:ℂ) else 0) else 0 := by
        apply sum_congr rfl
        intro t _
        by_cases a : t ∈ I <;> by_cases b : t+x ∈ I <;> simp [f,a,b]
      _ = ∑ t : G, if t ∈ I then (if t-x ∈ I then (1:ℂ) else 0) else 0 :=
        Equiv.sum_comp (Equiv.addRight x) (fun t : G => if t ∈ I then (if t-x ∈ I then (1:ℂ) else 0) else 0)
      _ = _ := by rw [←sum_filter]; simp
  have diag (x : G) : (bandTriangle I x:ℂ)=(c:ℂ)*complexCorrelation f x := by
    rw [complexCorrelation,Fintype.expect_eq_sum_div_card,trace]
    simp only [bandTriangle,c,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
    push_cast
    field_simp
    apply sum_congr rfl
    intro t _
    by_cases h : t-x ∈ I <;> simp [h]
  have unit : bandTriangle I 0=1 := by simp [bandTriangle,ip]
  calc
    _ = ‖(c:ℂ)‖*physicalFourierAlgebra (complexCorrelation f) := by
      simp_rw [diag]
      exact original_fourier_algebra_scale _ _
    _ = c*(complexCorrelation f 0).re := by simp [original_autocorrelation_algebra_at_zero,abs_of_nonneg cp]
    _ = ((bandTriangle I 0:ℂ)).re := by rw [diag,Complex.re_ofReal_mul]
    _ = 1 := by rw [unit]; norm_num

/-- Affine tests of linear dependencies in the joint hidden-label tuple
retain their original Fourier-algebra bound even when the linear map has a kernel. -/
theorem original_fourier_algebra_affine {H G : Type*} [Fintype H] [AddCommGroup H] [Fintype G]
    [AddCommGroup G] (f : G → ℂ) (L : H →+ G) (a : G) :
    physicalFourierAlgebra (fun x => f (L x+a)) ≤ physicalFourierAlgebra f := by
  classical
  let c (χ : AddChar G ℂ) := fourierCoeff f χ*χ a
  let mode (χ : AddChar G ℂ) := χ.compAddMonoidHom L
  have exp (x : H) : f (L x+a)=∑ χ, c χ*mode χ x := by
    rw [←fourier_expansion f (L x+a)]
    apply sum_congr rfl
    intro χ _
    simp only [c,mode,AddChar.compAddMonoidHom_apply,AddChar.map_add_eq_mul]
    ring
  apply (algebra_of_original_character_mixture c mode _ exp).trans_eq
  simp only [c,norm_mul,AddChar.norm_apply,mul_one,physicalFourierAlgebra]

theorem genuine_affine_equation_test {H G : Type*} [Fintype H] [AddCommGroup H] [Fintype G]
    [AddCommGroup G] [DecidableEq G] (L : H →+ G) (a : G) :
    physicalFourierAlgebra (fun x => if L x=a then (1:ℂ) else 0) ≤ 1 := by
  classical
  have ind (x : H) : (if L x=a then (1:ℂ) else 0)=(bandTriangle ({0}:Finset G) (L x+(-a)):ℂ) := by
    by_cases yes : L x=a
    · simp [bandTriangle,yes]
    · have no : L x+(-a)≠0 := by simpa only [sub_eq_add_neg] using (sub_ne_zero.mpr yes)
      simp [bandTriangle,yes,no,Finset.filter_singleton]
  simp_rw [ind]
  exact (original_fourier_algebra_affine (fun x => (bandTriangle ({0}:Finset G) x:ℂ)) L (-a)).trans_eq
    (genuine_band_fourier_algebra {0} (singleton_nonempty _))

end E138Regularity.PhysicalProbeSampling
