import FiveCorrectedIdealPullback
import Mathlib.RingTheory.Ideal.Span

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open IntegralTower GeometricOdd
noncomputable section

theorem point_coordinates_unique
    {k : Type*} [Field k] (P : k[X]) (u v u' v' : k)
    (point : v ^ 2 = P.eval u)
    (same : pointIdeal P u' v' = pointIdeal P u v) :
    u' = u ∧ v' = v := by
  have hx : xcoord P - scalar P u' ∈ pointIdeal P u' v' :=
    Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hy : ycoord P - scalar P v' ∈ pointIdeal P u' v' :=
    Submodule.mem_sup_left (Ideal.subset_span rfl)
  rw [same, point_kernel P u v point] at hx hy
  change evalPoint P u v point (xcoord P - scalar P u') = 0 at hx
  change evalPoint P u v point (ycoord P - scalar P v') = 0 at hy
  simp [evalPoint, xcoord, scalar] at hx
  simp [evalPoint, ycoord, scalar] at hy
  exact ⟨hx.symm, hy.symm⟩

theorem point_ideal_affine_image
    {k : Type*} [Field k] (P : k[X])
    (alpha : doubleCover P ≃+* doubleCover P) (sigma : k ≃+* k)
    (coefficients : ∀ c, alpha (scalar P c) = scalar P (sigma c))
    (a b d : k) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)
    (u v : k) :
    (pointIdeal P u v).map alpha.toRingHom =
      pointIdeal P ((sigma u - a) / b) (sigma v / d) := by
  have bx :
      alpha (xcoord P - scalar P u) =
        scalar P b * (xcoord P - scalar P ((sigma u - a) / b)) := by
    rw [map_sub, coefficients, abscissa]
    have product : b * ((sigma u - a) / b) = sigma u - a := by
      field_simp [nonzeroB]
    have constant := congrArg (scalar P) product
    rw [map_mul, map_sub] at constant
    linear_combination constant
  have dy :
      alpha (ycoord P - scalar P v) =
        scalar P d * (ycoord P - scalar P (sigma v / d)) := by
    rw [map_sub, coefficients, ordinate]
    have product : d * (sigma v / d) = sigma v := by field_simp [nonzeroD]
    have constant := congrArg (scalar P) product
    rw [map_mul] at constant
    linear_combination constant
  have unitB : IsUnit (scalar P b) := (isUnit_iff_ne_zero.mpr nonzeroB).map (scalar P)
  have unitD : IsUnit (scalar P d) := (isUnit_iff_ne_zero.mpr nonzeroD).map (scalar P)
  simp only [pointIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    bx, dy, Ideal.span_singleton_mul_left_unit unitB,
    Ideal.span_singleton_mul_left_unit unitD]

theorem height_one_image
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (alpha : R ≃+* R) (q : HeightOneSpectrum R) :
    ((HeightOneSpectrum.equivOfRingEquiv alpha) q).asIdeal =
      q.asIdeal.map alpha.toRingHom := by
  change q.asIdeal.comap alpha.symm.toRingHom = _
  exact (Ideal.map_comap_of_equiv alpha).symm

theorem affine_prime_coordinates
    {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (alpha : doubleCover P ≃+* doubleCover P) (sigma : k ≃+* k)
    (coefficients : ∀ c, alpha (scalar P c) = scalar P (sigma c))
    (a b d : k) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)
    (q : HeightOneSpectrum (doubleCover P)) :
    primeCoordinates P ((HeightOneSpectrum.equivOfRingEquiv alpha) q) =
      ((sigma (primeCoordinates P q).1 - a) / b,
        sigma (primeCoordinates P q).2 / d) := by
  let q' := (HeightOneSpectrum.equivOfRingEquiv alpha) q
  let u := (sigma (primeCoordinates P q).1 - a) / b
  let v := sigma (primeCoordinates P q).2 / d
  have equality :
      pointIdeal P u v =
        pointIdeal P (primeCoordinates P q').1 (primeCoordinates P q').2 := by
    calc
      _ = (pointIdeal P (primeCoordinates P q).1 (primeCoordinates P q).2).map
          alpha.toRingHom :=
        (point_ideal_affine_image P alpha sigma coefficients a b d nonzeroB nonzeroD
          abscissa ordinate _ _).symm
      _ = q.asIdeal.map alpha.toRingHom := by rw [(prime_coordinates_spec P q).2]
      _ = q'.asIdeal := (height_one_image alpha q).symm
      _ = _ := (prime_coordinates_spec P q').2.symm
  obtain ⟨hx, hy⟩ := point_coordinates_unique P
    (primeCoordinates P q').1 (primeCoordinates P q').2 u v
    (prime_coordinates_spec P q').1 equality
  exact Prod.ext hx.symm hy.symm

def integralIdealAction
    {R : Type*} [CommRing R] [IsDedekindDomain R] (alpha : R ≃+* R) :
    (Ideal R)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨I.val.map alpha.toRingHom,
    mem_nonZeroDivisors_iff_ne_zero.mpr
      ((Ideal.map_eq_bot_iff_of_injective alpha.injective).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩
  map_one' := Subtype.ext (map_one (Ideal.mapHom alpha.toRingHom))
  map_mul' I J := Subtype.ext (map_mul (Ideal.mapHom alpha.toRingHom) I.val J.val)

theorem integral_ideal_action_prime
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (alpha : R ≃+* R) (q : HeightOneSpectrum R) :
    integralIdealAction alpha (nonzeroPrimeIdeal q) =
      nonzeroPrimeIdeal ((HeightOneSpectrum.equivOfRingEquiv alpha) q) := by
  apply Subtype.ext
  exact (height_one_image alpha q).symm

#print axioms point_coordinates_unique
#print axioms point_ideal_affine_image
#print axioms height_one_image
#print axioms affine_prime_coordinates
#print axioms integral_ideal_action_prime

end
end BealCM.FiveFibre.ProjectiveCorrespondence
