import FiveFractionalDivisorOrder
import FiveOddBoundaryValuations

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

private theorem one_add_nonzero (I : FractionalIdeal R⁰ L) : 1 + I ≠ 0 := by
  intro zero
  have contained : (1 : FractionalIdeal R⁰ L) ≤ 1 + I := by
    rw [← FractionalIdeal.sup_eq_add]
    exact le_sup_left
  exact one_ne_zero (FractionalIdeal.le_zero_iff.mp (contained.trans zero.le))

/-- This fractional ideal records the complete pullback of the odd
curve's unique infinity, including poles of the first projection on
the second projection's affine normalization. -/
def infinityPullback (x y : L) : FractionalIdeal R⁰ L :=
  (1 + FractionalIdeal.spanSingleton R⁰ x) ^ 2 *
    (1 + FractionalIdeal.spanSingleton R⁰ y)⁻¹

theorem infinityPullback_nonzero (x y : L) :
    infinityPullback (R := R) x y ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (one_add_nonzero _)) (inv_ne_zero (one_add_nonzero _))

/-- The finite point minus infinity has this corrected fractional
ideal. The exponent four adjusts the raw ordinate generator's pole
order five to the degree-one normalization. -/
def normalizedPointPullback (x y u v : L) : FractionalIdeal R⁰ L :=
  (FractionalIdeal.spanSingleton R⁰ (x - u) +
    FractionalIdeal.spanSingleton R⁰ (y - v)) * infinityPullback (R := R) x y ^ 4

theorem normalizedPointPullback_nonzero (x y u v : L) (abscissa : x - u ≠ 0) :
    normalizedPointPullback (R := R) x y u v ≠ 0 := by
  have nonzeroPair :
      FractionalIdeal.spanSingleton R⁰ (x - u) +
        FractionalIdeal.spanSingleton R⁰ (y - v) ≠ (0 : FractionalIdeal R⁰ L) := by
    intro zero
    have nonzeroSpan :
        (FractionalIdeal.spanSingleton R⁰ (x - u) : FractionalIdeal R⁰ L) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr abscissa
    apply nonzeroSpan
    have contained :
        FractionalIdeal.spanSingleton R⁰ (x - u) ≤
          FractionalIdeal.spanSingleton R⁰ (x - u) +
            FractionalIdeal.spanSingleton R⁰ (y - v) := by
      rw [← FractionalIdeal.sup_eq_add]
      exact le_sup_left
    exact FractionalIdeal.le_zero_iff.mp (contained.trans zero.le)
  exact mul_ne_zero nonzeroPair (pow_ne_zero 4 (infinityPullback_nonzero x y))

theorem infinityPullback_count (q : HeightOneSpectrum R) (x y : L)
    (nonzeroX : x ≠ 0) (nonzeroY : y ≠ 0) :
    FractionalIdeal.count L q (infinityPullback (R := R) x y) =
      2 * min 0 (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ x)) -
        min 0 (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ y)) := by
  rw [infinityPullback,
    FractionalIdeal.count_mul L q
      (pow_ne_zero 2 (one_add_nonzero _)) (inv_ne_zero (one_add_nonzero _)),
    FractionalIdeal.count_pow, FractionalIdeal.count_inv,
    count_add q (1 : FractionalIdeal R⁰ L) (FractionalIdeal.spanSingleton R⁰ x)
      one_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroX),
    count_add q (1 : FractionalIdeal R⁰ L) (FractionalIdeal.spanSingleton R⁰ y)
      one_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroY),
    FractionalIdeal.count_one]
  ring

/-- At every actual pole place, the correction has order e and the
normalized point has order minus e. -/
theorem normalized_point_pole_count
    (q : HeightOneSpectrum R) (x y u v : L) (e : ℤ) (positive : 0 < e)
    (abscissa : fractionalPlace q x = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : fractionalPlace q y = ((-5 * e : ℤ) : WithTop ℤ))
    (pointX : fractionalPlace q (x - u) = ((-2 * e : ℤ) : WithTop ℤ))
    (pointY : fractionalPlace q (y - v) = ((-5 * e : ℤ) : WithTop ℤ)) :
    FractionalIdeal.count L q (infinityPullback (R := R) x y) = e ∧
      FractionalIdeal.count L q (normalizedPointPullback (R := R) x y u v) = -e := by
  have atZero : fractionalPlace q (0 : L) = ⊤ := by simp
  have nonzeroX : x ≠ 0 := by
    intro zero
    rw [zero, atZero] at abscissa
    exact WithTop.coe_ne_top abscissa.symm
  have nonzeroY : y ≠ 0 := by
    intro zero
    rw [zero, atZero] at ordinate
    exact WithTop.coe_ne_top ordinate.symm
  have nonzeroPointX : x - u ≠ 0 := by
    intro zero
    rw [zero, atZero] at pointX
    exact WithTop.coe_ne_top pointX.symm
  have nonzeroPointY : y - v ≠ 0 := by
    intro zero
    rw [zero, atZero] at pointY
    exact WithTop.coe_ne_top pointY.symm
  have countX : FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ x) = -2 * e :=
    WithTop.coe_injective ((fractionalPlace_nonzero q x nonzeroX).symm.trans abscissa)
  have countY : FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ y) = -5 * e :=
    WithTop.coe_injective ((fractionalPlace_nonzero q y nonzeroY).symm.trans ordinate)
  have countPointX : FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (x - u)) =
      -2 * e := WithTop.coe_injective
        ((fractionalPlace_nonzero q (x - u) nonzeroPointX).symm.trans pointX)
  have countPointY : FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (y - v)) =
      -5 * e := WithTop.coe_injective
        ((fractionalPlace_nonzero q (y - v) nonzeroPointY).symm.trans pointY)
  have infinity : FractionalIdeal.count L q (infinityPullback (R := R) x y) = e := by
    rw [infinityPullback_count q x y nonzeroX nonzeroY, countX, countY]
    omega
  refine ⟨infinity, ?_⟩
  have pair_nonzero :
      FractionalIdeal.spanSingleton R⁰ (x - u) +
        FractionalIdeal.spanSingleton R⁰ (y - v) ≠ (0 : FractionalIdeal R⁰ L) := by
    intro zero
    apply normalizedPointPullback_nonzero (R := R) x y u v nonzeroPointX
    simp [normalizedPointPullback, zero]
  rw [normalizedPointPullback,
    FractionalIdeal.count_mul L q pair_nonzero
      (pow_ne_zero 4 (infinityPullback_nonzero x y)),
    FractionalIdeal.count_pow, infinity,
    count_add q _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroPointX)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroPointY),
    countPointX, countPointY]
  omega

/-- The correction is trivial at every place where both coordinates
are integral. -/
theorem infinityPullback_regular_count
    (q : HeightOneSpectrum R) (x y : L) (nonzeroX : x ≠ 0) (nonzeroY : y ≠ 0)
    (abscissa : 0 ≤ fractionalPlace q x) (ordinate : 0 ≤ fractionalPlace q y) :
    FractionalIdeal.count L q (infinityPullback (R := R) x y) = 0 := by
  have countX : 0 ≤ FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ x) := by
    exact_mod_cast (show (0 : WithTop ℤ) ≤
      (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ x) : WithTop ℤ) by
        rwa [← fractionalPlace_nonzero q x nonzeroX])
  have countY : 0 ≤ FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ y) := by
    exact_mod_cast (show (0 : WithTop ℤ) ≤
      (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ y) : WithTop ℤ) by
        rwa [← fractionalPlace_nonzero q y nonzeroY])
  rw [infinityPullback_count q x y nonzeroX nonzeroY]
  omega

#print axioms infinityPullback_nonzero
#print axioms normalizedPointPullback_nonzero
#print axioms infinityPullback_count
#print axioms normalized_point_pole_count
#print axioms infinityPullback_regular_count

end
end BealCM.FiveFibre.ProjectiveCorrespondence
