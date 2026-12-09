import FiveRegularPointPullback
import FivePointProductNormDegree
import FiveOddPrincipalPoles

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

theorem fractional_ideal_eq_of_counts
    {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (I J : FractionalIdeal R⁰ L) (nonzeroI : I ≠ 0) (nonzeroJ : J ≠ 0)
    (counts : ∀ q : HeightOneSpectrum R,
      FractionalIdeal.count L q I = FractionalIdeal.count L q J) : I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L nonzeroI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L nonzeroJ]
  apply finprod_congr
  intro q
  rw [counts q]

/-- The corrected point pullback preserves every genuine principal
relation on the complete smooth odd curve, including all places where
the first projection has poles on the chosen affine normalization. -/
theorem complete_principal_point_pullback
    {k R L : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (coefficientMap : k →+* R) (P : k[X]) [IsDomain (doubleCover P)]
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    {ι : Type*} [Fintype ι] (u v : ι → k)
    (points : ∀ i, (v i) ^ 2 = P.eval (u i))
    (a : doubleCover P) (nonzero : a ≠ 0)
    (principal : (∏ i, pointIdeal P (u i) (v i)) = Ideal.span {a}) :
    (∏ i, normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
      (j (scalar P (u i))) (j (scalar P (v i)))) =
      FractionalIdeal.spanSingleton R⁰ (j a) := by
  classical
  have differences (i : ι) :=
    embedded_coordinate_differences_nonzero P j injective (u i) (v i)
  have factors_nonzero (i : ι) :
      normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P (u i))) (j (scalar P (v i))) ≠ 0 :=
    normalizedPointPullback_nonzero _ _ _ _ (differences i).1
  have nonzeroA : j a ≠ 0 := by
    intro zero
    exact nonzero (injective (by simpa only [map_zero] using zero))
  apply fractional_ideal_eq_of_counts _ _
    (Finset.prod_ne_zero_iff.mpr (fun i _ => factors_nonzero i))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr nonzeroA)
  intro q
  rcases complete_boundary_orders coefficientMap P degree j injective coefficients q with
    regular | ⟨e, positive, abscissa, ordinate, _, point_counts⟩
  · exact regular_principal_point_product_count coefficientMap P j injective coefficients q
      regular.1 regular.2 u v a nonzero principal
  · have units (c : k) (nonzero : c ≠ 0) :
        fractionalPlace q (j (scalar P c)) = 0 := by
      rw [coefficients c]
      exact fractionalPlace_unit q (coefficientMap c)
        ((isUnit_iff_ne_zero.mpr nonzero).map coefficientMap)
    have order := odd_regular_function_pole P (fractionalPlace q) j units e positive
      abscissa ordinate a nonzero
    rw [principal_point_product_norm_degree P smooth u v points a nonzero principal] at order
    have principal_count :
        FractionalIdeal.count L q (FractionalIdeal.spanSingleton R⁰ (j a)) =
          -e * (Fintype.card ι : ℤ) :=
      WithTop.coe_injective ((fractionalPlace_nonzero q (j a) nonzeroA).symm.trans order)
    rw [FractionalIdeal.count_prod L q Finset.univ _ (fun i _ => factors_nonzero i),
      principal_count]
    simp only [point_counts]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

#print axioms fractional_ideal_eq_of_counts
#print axioms complete_principal_point_pullback

end
end BealCM.FiveFibre.ProjectiveCorrespondence
