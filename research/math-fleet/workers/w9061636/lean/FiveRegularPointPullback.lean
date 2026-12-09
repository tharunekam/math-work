import FiveValuedIdealProducts
import FiveProjectiveBoundaryOrders

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- Regularity of the two curve coordinates implies regularity of
every element of the actual affine coordinate ring. -/
theorem curve_regular_function_values
    {k L : Type*} [Field k] [Field L] (P : k[X])
    (ν : AddValuation L (WithTop ℤ)) (j : doubleCover P →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (j (scalar P a)) = 0)
    (abscissa : 0 ≤ ν (j (xcoord P))) :
    ∀ a : doubleCover P, 0 ≤ ν (j a) := by
  let g := j.comp (algebraMap k[X] (doubleCover P))
  have point : j (ycoord P) ^ 2 = g P := by
    have square :
        (ycoord P) ^ 2 = algebraMap k[X] (doubleCover P) P := by
      change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
      rfl
    change j (ycoord P) ^ 2 = j (algebraMap k[X] (doubleCover P) P)
    simpa only [map_pow] using congrArg j square
  have ordinate := odd_curve_integral_coordinates ν g coefficients P
    (j (ycoord P)) point abscissa
  intro a
  have decomposition : j a = g a.re + g a.im * j (ycoord P) := by
    change j a = j _ + j _ * j _
    rw [← map_mul, ← map_add]
    apply congrArg j
    apply QuadraticAlgebra.ext <;>
      simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [decomposition]
  apply ν.map_le_add (nonnegative_polynomial_value ν g coefficients abscissa a.re)
  rw [ν.map_mul]
  exact add_nonneg (nonnegative_polynomial_value ν g coefficients abscissa a.im) ordinate

theorem normalized_point_regular_count
    {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (q : HeightOneSpectrum R) (x y u v : L)
    (nonzeroX : x - u ≠ 0) (nonzeroY : y - v ≠ 0)
    (boundary : FractionalIdeal.count L q (infinityPullback (R := R) x y) = 0) :
    FractionalIdeal.count L q (normalizedPointPullback (R := R) x y u v) =
      min (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (x - u)))
        (FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (y - v))) := by
  have pair_nonzero :
      FractionalIdeal.spanSingleton R⁰ (x - u) +
        FractionalIdeal.spanSingleton R⁰ (y - v) ≠ (0 : FractionalIdeal R⁰ L) := by
    intro zero
    apply normalizedPointPullback_nonzero (R := R) x y u v nonzeroX
    simp [normalizedPointPullback, zero]
  rw [normalizedPointPullback,
    FractionalIdeal.count_mul L q pair_nonzero
      (pow_ne_zero 4 (infinityPullback_nonzero x y)),
    FractionalIdeal.count_pow, boundary, mul_zero, add_zero,
    count_add q _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroX)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroY)]

/-- At each regular place the corrected pullback preserves every
actual principal product of point ideals. -/
theorem regular_principal_point_product_count
    {k R L : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (coefficientMap : k →+* R) (P : k[X])
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    (q : HeightOneSpectrum R)
    (abscissa : 0 ≤ fractionalPlace q (j (xcoord P)))
    (boundary : FractionalIdeal.count L q
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) = 0)
    {ι : Type*} [Fintype ι] (u v : ι → k)
    (a : doubleCover P) (nonzero : a ≠ 0)
    (principal : (∏ i, pointIdeal P (u i) (v i)) = Ideal.span {a}) :
    FractionalIdeal.count L q
      (∏ i, normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P (u i))) (j (scalar P (v i)))) =
      FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (j a)) := by
  classical
  let ν : AddValuation L (WithTop ℤ) := fractionalPlace q
  have units (c : k) (nonzero : c ≠ 0) : ν (j (scalar P c)) = 0 := by
    rw [coefficients c]
    exact fractionalPlace_unit q (coefficientMap c)
      ((isUnit_iff_ne_zero.mpr nonzero).map coefficientMap)
  have regular := curve_regular_function_values P ν j units abscissa
  let z (i : ι) := ycoord P - scalar P (v i)
  let t (i : ι) := xcoord P - scalar P (u i)
  let az (i : ι) := FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (j (z i)))
  let ax (i : ι) := FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (j (t i)))
  have differences (i : ι) := embedded_coordinate_differences_nonzero P j injective (u i) (v i)
  have valueZ (i : ι) : ν (j (z i)) = (az i : WithTop ℤ) := by
    apply fractionalPlace_nonzero
    simpa only [z, map_sub] using (differences i).2
  have valueT (i : ι) : ν (j (t i)) = (ax i : WithTop ℤ) := by
    apply fractionalPlace_nonzero
    simpa only [t, map_sub] using (differences i).1
  have value := principal_pair_product_value ν j regular z t az ax valueZ valueT a principal
  have nonzeroA : j a ≠ 0 := by
    intro zero
    exact nonzero (injective (by simpa only [map_zero] using zero))
  have principal_count :
      FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (j a)) =
        ∑ i, min (az i) (ax i) :=
    WithTop.coe_injective ((fractionalPlace_nonzero q (j a) nonzeroA).symm.trans value)
  rw [FractionalIdeal.count_prod L q Finset.univ _ (fun i _ =>
    normalizedPointPullback_nonzero _ _ _ _ (differences i).1), principal_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [normalized_point_regular_count q _ _ _ _ (differences i).1 (differences i).2 boundary]
  simp only [az, ax, z, t, map_sub, min_comm]

#print axioms curve_regular_function_values
#print axioms normalized_point_regular_count
#print axioms regular_principal_point_product_count

end
end BealCM.FiveFibre.ProjectiveCorrespondence
