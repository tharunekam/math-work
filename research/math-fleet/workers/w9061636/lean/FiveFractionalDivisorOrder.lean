import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

/-- Prime multiplicity turns an integral ideal sum into a minimum. -/
theorem count_integral_sup (v : HeightOneSpectrum R) (I J : Ideal R)
    (nonzeroI : I ≠ ⊥) (nonzeroJ : J ≠ ⊥) :
    FractionalIdeal.count L v ((I ⊔ J : Ideal R) : FractionalIdeal R⁰ L) =
      min (FractionalIdeal.count L v (I : FractionalIdeal R⁰ L))
        (FractionalIdeal.count L v (J : FractionalIdeal R⁰ L)) := by
  have count (A : Ideal R) (nonzero : A ≠ ⊥) :
      FractionalIdeal.count L v (A : FractionalIdeal R⁰ L) =
        (multiplicity v.asIdeal A : ℤ) := by
    rw [FractionalIdeal.count_coe L v nonzero,
      Ideal.count_associates_factors_eq nonzero v.isPrime v.ne_bot,
      HeightOneSpectrum.count_normalizedFactors_eq_multiplicity nonzero v]
  rw [count _ (ne_bot_of_le_ne_bot nonzeroI le_sup_left), count I nonzeroI,
    count J nonzeroJ]
  exact_mod_cast v.multiplicity_sup nonzeroI nonzeroJ

/-- Clearing one common denominator extends the minimum formula to
the actual fractional ideals. -/
theorem count_add (v : HeightOneSpectrum R) (I J : FractionalIdeal R⁰ L)
    (nonzeroI : I ≠ 0) (nonzeroJ : J ≠ 0) :
    FractionalIdeal.count L v (I + J) =
      min (FractionalIdeal.count L v I) (FractionalIdeal.count L v J) := by
  let D : FractionalIdeal R⁰ L :=
    FractionalIdeal.spanSingleton R⁰ (algebraMap R L (I.den.val * J.den.val))
  let A : Ideal R := Ideal.span {J.den.val} * I.num
  let B : Ideal R := Ideal.span {I.den.val} * J.num
  have nonzeroD : D ≠ 0 := by
    apply FractionalIdeal.spanSingleton_ne_zero_iff.mpr
    intro zero
    have product : I.den.val * J.den.val = 0 :=
      (IsFractionRing.injective R L) (by simpa only [map_zero] using zero)
    exact (mul_ne_zero (nonZeroDivisors.ne_zero I.den.property)
      (nonZeroDivisors.ne_zero J.den.property)) product
  have imageI : (A : FractionalIdeal R⁰ L) = D * I := by
    simp only [A, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.den_mul_self_eq_num']
    dsimp only [D]
    rw [map_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
    ring
  have imageJ : (B : FractionalIdeal R⁰ L) = D * J := by
    simp only [B, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.den_mul_self_eq_num']
    dsimp only [D]
    rw [map_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
    ring
  have nonzeroA : A ≠ ⊥ := by
    intro zero
    apply mul_ne_zero nonzeroD nonzeroI
    rw [← imageI, zero]
    simp
  have nonzeroB : B ≠ ⊥ := by
    intro zero
    apply mul_ne_zero nonzeroD nonzeroJ
    rw [← imageJ, zero]
    simp
  have nonzeroSum : I + J ≠ 0 := by
    intro zero
    apply nonzeroI
    have contains : I ≤ I + J := by
      rw [← FractionalIdeal.sup_eq_add]
      exact le_sup_left
    exact FractionalIdeal.le_zero_iff.mp (contains.trans zero.le)
  have imageSum : ((A ⊔ B : Ideal R) : FractionalIdeal R⁰ L) = D * (I + J) := by
    rw [FractionalIdeal.coeIdeal_sup, imageI, imageJ, mul_add]
  have equation := count_integral_sup (L := L) v A B nonzeroA nonzeroB
  rw [imageSum, imageI, imageJ,
    FractionalIdeal.count_mul L v nonzeroD nonzeroSum,
    FractionalIdeal.count_mul L v nonzeroD nonzeroI,
    FractionalIdeal.count_mul L v nonzeroD nonzeroJ] at equation
  omega

private def principalOrder (v : HeightOneSpectrum R) (x : L) : WithTop ℤ := by
  classical
  exact if x = 0 then ⊤ else
    (FractionalIdeal.count L v (FractionalIdeal.spanSingleton R⁰ x) : WithTop ℤ)

/-- The actual prime-factor exponent defines its additive discrete
valuation on the whole fraction field. -/
def fractionalPlace (v : HeightOneSpectrum R) : AddValuation L (WithTop ℤ) := by
  classical
  apply AddValuation.of (principalOrder v)
  · simp [principalOrder]
  · simp [principalOrder, FractionalIdeal.count_one]
  · intro x y
    by_cases zeroX : x = 0
    · simp [zeroX, principalOrder]
    by_cases zeroY : y = 0
    · simp [zeroY, principalOrder]
    by_cases zeroSum : x + y = 0
    · simp [zeroSum, principalOrder]
    have nonzeroX : FractionalIdeal.spanSingleton R⁰ x ≠
        (0 : FractionalIdeal R⁰ L) := FractionalIdeal.spanSingleton_ne_zero_iff.mpr zeroX
    have nonzeroY : FractionalIdeal.spanSingleton R⁰ y ≠
        (0 : FractionalIdeal R⁰ L) := FractionalIdeal.spanSingleton_ne_zero_iff.mpr zeroY
    have nonzeroXY : FractionalIdeal.spanSingleton R⁰ (x + y) ≠
        (0 : FractionalIdeal R⁰ L) := FractionalIdeal.spanSingleton_ne_zero_iff.mpr zeroSum
    have contained :
        FractionalIdeal.spanSingleton R⁰ (x + y) ≤
          FractionalIdeal.spanSingleton R⁰ x + FractionalIdeal.spanSingleton R⁰ y := by
      apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
      exact (FractionalIdeal.mem_add _ _ _).mpr
        ⟨x, FractionalIdeal.mem_spanSingleton_self _ _,
          y, FractionalIdeal.mem_spanSingleton_self _ _, rfl⟩
    have bound := FractionalIdeal.count_mono L v nonzeroXY contained
    rw [count_add v _ _ nonzeroX nonzeroY] at bound
    simp only [principalOrder, if_neg zeroX, if_neg zeroY, if_neg zeroSum]
    exact_mod_cast bound
  · intro x y
    by_cases zeroX : x = 0
    · simp [zeroX, principalOrder]
    by_cases zeroY : y = 0
    · simp [zeroY, principalOrder]
    simp only [principalOrder, if_neg zeroX, if_neg zeroY,
      if_neg (mul_ne_zero zeroX zeroY),
      ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul L v
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr zeroX)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr zeroY),
      WithTop.coe_add]

theorem fractionalPlace_nonzero (v : HeightOneSpectrum R) (x : L) (nonzero : x ≠ 0) :
    fractionalPlace v x =
      (FractionalIdeal.count L v (FractionalIdeal.spanSingleton R⁰ x) : WithTop ℤ) := by
  simp [fractionalPlace, principalOrder, nonzero]

/-- Every unit of the actual coefficient order has valuation zero. -/
theorem fractionalPlace_unit (v : HeightOneSpectrum R) (a : R) (unit : IsUnit a) :
    fractionalPlace v (algebraMap R L a) = 0 := by
  have nonzero : algebraMap R L a ≠ 0 := (unit.map (algebraMap R L)).ne_zero
  rw [fractionalPlace_nonzero v _ nonzero,
    ← FractionalIdeal.coeIdeal_span_singleton]
  have principal : (Ideal.span {a} : Ideal R) = ⊤ :=
    Ideal.span_singleton_eq_top.mpr unit
  rw [principal, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  rfl

#print axioms count_integral_sup
#print axioms count_add
#print axioms fractionalPlace
#print axioms fractionalPlace_nonzero
#print axioms fractionalPlace_unit

end
end BealCM.FiveFibre.ProjectiveCorrespondence
