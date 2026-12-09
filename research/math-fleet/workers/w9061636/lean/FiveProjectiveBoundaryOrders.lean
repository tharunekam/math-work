import FiveFractionalBoundaryCorrection
import FiveGenericOddPoints

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

theorem embedded_coordinate_differences_nonzero
    {k L : Type*} [Field k] [Field L] (P : k[X])
    (j : doubleCover P →+* L) (injective : Function.Injective j) (u v : k) :
    j (xcoord P) - j (scalar P u) ≠ 0 ∧
      j (ycoord P) - j (scalar P v) ≠ 0 := by
  constructor
  · intro zero
    have relation : xcoord P - scalar P u = 0 := by
      apply injective
      simpa only [map_sub, map_zero] using zero
    have polynomial := congrArg QuadraticAlgebra.re relation
    exact X_sub_C_ne_zero u (by simpa [xcoord, scalar] using polynomial)
  · intro zero
    have relation : ycoord P - scalar P v = 0 := by
      apply injective
      simpa only [map_sub, map_zero] using zero
    have polynomial := congrArg QuadraticAlgebra.im relation
    simp [ycoord, scalar] at polynomial

/-- The actual fractional ideal H has exactly the pullback-infinity
orders at every prime of the affine normalization. The same computation
gives the full pole contribution for every normalized point divisor. -/
theorem complete_boundary_orders
    {k R L : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (ι : k →+* R) (P : k[X]) (degree : P.natDegree = 5)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (ι a))
    (q : HeightOneSpectrum R) :
    let x := j (xcoord P)
    let y := j (ycoord P)
    (0 ≤ fractionalPlace q x ∧
      FractionalIdeal.count L q (infinityPullback (R := R) x y) = 0) ∨
    ∃ e : ℤ, 0 < e ∧
      fractionalPlace q x = ((-2 * e : ℤ) : WithTop ℤ) ∧
      fractionalPlace q y = ((-5 * e : ℤ) : WithTop ℤ) ∧
      FractionalIdeal.count L q (infinityPullback (R := R) x y) = e ∧
      ∀ u v : k,
        FractionalIdeal.count L q (normalizedPointPullback (R := R)
          x y (j (scalar P u)) (j (scalar P v))) = -e := by
  let x := j (xcoord P)
  let y := j (ycoord P)
  let g := j.comp (algebraMap k[X] (doubleCover P))
  let ν : AddValuation L (WithTop ℤ) := fractionalPlace q
  have units (a : k) (nonzero : a ≠ 0) : ν (g (C a)) = 0 := by
    change fractionalPlace q (j (scalar P a)) = 0
    rw [coefficients a]
    exact fractionalPlace_unit q (ι a) ((isUnit_iff_ne_zero.mpr nonzero).map ι)
  have point : y ^ 2 = g P := by
    have square :
        (ycoord P) ^ 2 = algebraMap k[X] (doubleCover P) P := by
      change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
      rfl
    change j (ycoord P) ^ 2 = j (algebraMap k[X] (doubleCover P) P)
    simpa only [map_pow] using congrArg j square
  have nonzeroX : x ≠ 0 := by
    simpa only [map_zero, sub_zero] using
      (embedded_coordinate_differences_nonzero P j injective 0 0).1
  have nonzeroY : y ≠ 0 := by
    simpa only [map_zero, sub_zero] using
      (embedded_coordinate_differences_nonzero P j injective 0 0).2
  by_cases regular : 0 ≤ ν x
  · left
    refine ⟨regular, ?_⟩
    exact infinityPullback_regular_count q x y nonzeroX nonzeroY regular
      (odd_curve_integral_coordinates ν g units P y point regular)
  · have pole : ν x < 0 := lt_of_not_ge regular
    obtain ⟨e, positive, abscissa, ordinate⟩ :=
      odd_curve_pole_orders ν g units P degree y point pole
    have differences (u v : k) :=
      odd_boundary_point_orders ν g units x y e positive abscissa ordinate u v
    have normalized (u v : k) :=
      normalized_point_pole_count q x y (j (scalar P u)) (j (scalar P v)) e
        positive abscissa ordinate (differences u v).1 (differences u v).2
    exact Or.inr ⟨e, positive, abscissa, ordinate, (normalized 0 0).1,
      fun u v => (normalized u v).2⟩

/-- In particular, the constructed boundary ideal is effective at all
finite places of the chosen normalization. -/
theorem infinityPullback_nonnegative_counts
    {k R L : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (ι : k →+* R) (P : k[X]) (degree : P.natDegree = 5)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (ι a))
    (q : HeightOneSpectrum R) :
    0 ≤ FractionalIdeal.count L q
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) := by
  rcases complete_boundary_orders ι P degree j injective coefficients q with
    regular | ⟨e, positive, _, _, count, _⟩
  · rw [regular.2]
  · rw [count]
    exact positive.le

#print axioms embedded_coordinate_differences_nonzero
#print axioms complete_boundary_orders
#print axioms infinityPullback_nonnegative_counts

end
end BealCM.FiveFibre.ProjectiveCorrespondence
