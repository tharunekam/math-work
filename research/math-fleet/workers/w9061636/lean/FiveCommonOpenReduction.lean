import FiveDoubleCoverHomExt
import FiveDoubleCoverBase

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

variable {R k A B : Type*} [CommRing R] [CommRing k] [CommRing A] [CommRing B]

/-- Reduction on the two actual ordinate localizations. -/
def localizationReduction (red : R →+* k) (P : R[X]) (Q : k[X])
    (polynomial : P.map red = Q)
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    [Algebra (doubleCover Q) B] [IsLocalization.Away (ycoord Q) B] : A →+* B :=
  IsLocalization.Away.lift (ycoord P)
    (g := (algebraMap (doubleCover Q) B).comp (doubleCoverMap red P Q polynomial))
    (by
      simpa [doubleCoverMap, ycoord] using
        (IsLocalization.Away.algebraMap_isUnit (S := B) (ycoord Q)))

theorem localization_reduction_base (red : R →+* k) (P : R[X]) (Q : k[X])
    (polynomial : P.map red = Q)
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    [Algebra (doubleCover Q) B] [IsLocalization.Away (ycoord Q) B]
    (z : doubleCover P) :
    localizationReduction (A := A) (B := B) red P Q polynomial
      (algebraMap (doubleCover P) A z) =
      algebraMap (doubleCover Q) B (doubleCoverMap red P Q polynomial z) :=
  IsLocalization.Away.lift_eq (ycoord P) _ z

theorem localization_reduction_coordinates (red : R →+* k) (P : R[X]) (Q : k[X])
    (polynomial : P.map red = Q)
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    [Algebra (doubleCover Q) B] [IsLocalization.Away (ycoord Q) B] :
    let q := localizationReduction (A := A) (B := B) red P Q polynomial
    (∀ r, q (algebraMap (doubleCover P) A (scalar P r)) =
      algebraMap (doubleCover Q) B (scalar Q (red r))) ∧
    q (algebraMap (doubleCover P) A (xcoord P)) =
      algebraMap (doubleCover Q) B (xcoord Q) ∧
    q (algebraMap (doubleCover P) A (ycoord P)) =
      algebraMap (doubleCover Q) B (ycoord Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp [localization_reduction_base, scalar, doubleCoverMap]
  · simp [localization_reduction_base, xcoord, doubleCoverMap]
  · simp [localization_reduction_base, ycoord, doubleCoverMap]

/-- Surjective coefficient reduction remains surjective on the common
open, using the actual localized numerator and ordinate denominator. -/
theorem localization_reduction_surjective (red : R →+* k)
    (surjective : Function.Surjective red) (P : R[X]) (Q : k[X])
    (polynomial : P.map red = Q)
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    [Algebra (doubleCover Q) B] [IsLocalization.Away (ycoord Q) B] :
    Function.Surjective (localizationReduction (A := A) (B := B) red P Q polynomial) := by
  let q := localizationReduction (A := A) (B := B) red P Q polynomial
  let a := algebraMap (doubleCover P) A
  let b := algebraMap (doubleCover Q) B
  have on_base (z : doubleCover P) :
      q (a z) = b (doubleCoverMap red P Q polynomial z) :=
    localization_reduction_base red P Q polynomial z
  have on_y : q (a (ycoord P)) = b (ycoord Q) :=
    (localization_reduction_coordinates (A := A) (B := B) red P Q polynomial).2.2
  let inverse : A := IsLocalization.Away.invSelf (ycoord P)
  have inverse_relation : q inverse * b (ycoord Q) = 1 := by
    have relation := congrArg q
      (IsLocalization.Away.mul_invSelf (S := A) (ycoord P))
    simpa only [map_mul, map_one, on_y, mul_comm] using relation
  intro z
  obtain ⟨n, c, fraction⟩ := IsLocalization.Away.surj (ycoord Q) z
  obtain ⟨d, hd⟩ := doubleCoverMap_surjective red surjective P Q polynomial c
  refine ⟨a d * inverse ^ n, ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := B) (ycoord Q)).pow n).mul_right_cancel
  calc
    q (a d * inverse ^ n) * b (ycoord Q) ^ n =
        b (doubleCoverMap red P Q polynomial d) *
          (q inverse * b (ycoord Q)) ^ n := by
      rw [map_mul, map_pow, on_base, mul_pow]
      ring
    _ = b c := by rw [hd, inverse_relation, one_pow, mul_one]
    _ = z * b (ycoord Q) ^ n := fraction.symm

/-- Clearing the unit denominators proves the whole reduction square.
The hypotheses are the displayed rational coordinate equations on the
generic and closed common-open rings. -/
theorem rational_reduction_equivariance {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] (P : R[X])
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    (q : A →+* B) (χ : A ≃+* A) (ψ : B ≃+* B)
    (D : Aˣ) (u v : R)
    (coefficients : ∀ r,
      q (χ (algebraMap (doubleCover P) A (scalar P r))) =
        ψ (q (algebraMap (doubleCover P) A (scalar P r))))
    (generic_x : (D : A) * χ (algebraMap (doubleCover P) A (xcoord P)) =
      algebraMap (doubleCover P) A (scalar P u) *
        algebraMap (doubleCover P) A (xcoord P))
    (generic_y : (D : A) ^ 3 * χ (algebraMap (doubleCover P) A (ycoord P)) =
      algebraMap (doubleCover P) A (scalar P v) *
        algebraMap (doubleCover P) A (ycoord P))
    (closed_x : q (D : A) * ψ (q (algebraMap (doubleCover P) A (xcoord P))) =
      q (algebraMap (doubleCover P) A (scalar P u)) *
        q (algebraMap (doubleCover P) A (xcoord P)))
    (closed_y : q (D : A) ^ 3 * ψ (q (algebraMap (doubleCover P) A (ycoord P))) =
      q (algebraMap (doubleCover P) A (scalar P v)) *
        q (algebraMap (doubleCover P) A (ycoord P))) :
    q.comp χ.toRingHom = ψ.toRingHom.comp q := by
  apply localized_hom_ext P _ _ coefficients
  · change q (χ (algebraMap (doubleCover P) A (xcoord P))) =
      ψ (q (algebraMap (doubleCover P) A (xcoord P)))
    apply (D.isUnit.map q).mul_left_cancel
    calc
      _ = q ((D : A) * χ (algebraMap (doubleCover P) A (xcoord P))) := (map_mul q _ _).symm
      _ = _ := congrArg q generic_x
      _ = _ := by rw [map_mul, ← closed_x]
  · change q (χ (algebraMap (doubleCover P) A (ycoord P))) =
      ψ (q (algebraMap (doubleCover P) A (ycoord P)))
    apply ((D.isUnit.map q).pow 3).mul_left_cancel
    calc
      _ = q ((D : A) ^ 3 * χ (algebraMap (doubleCover P) A (ycoord P))) := by rw [map_mul, map_pow]
      _ = _ := congrArg q generic_y
      _ = _ := by rw [map_mul, ← closed_y]

#print axioms localization_reduction_coordinates
#print axioms localization_reduction_surjective
#print axioms rational_reduction_equivariance
end
end BealCM.FiveFibre.CommonOpen
