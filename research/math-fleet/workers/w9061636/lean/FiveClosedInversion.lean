import FiveCoordinateRing
import FiveDoubleCoverEmbedding
import FiveDoubleCoverHomExt
import FiveCommonOpenCoordinates

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

variable (k : Type*) [Field k]

/-- The actual function field of the closed quintic model. -/
abbrev ClosedFunctionField := FractionRing (CurveRing (0 : k))

def closedX : ClosedFunctionField k :=
  algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreX (0 : k))

def closedY : ClosedFunctionField k :=
  algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreY (0 : k))

def closedConstants : k →+* ClosedFunctionField k :=
  (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)).comp (constantMap (0 : k))

theorem closed_equation : closedY k ^ 2 = closedX k ^ 5 - closedX k := by
  simpa [closedX, closedY, closedConstants] using
    congrArg (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k))
      (genuine_curve_equation (0 : k))

theorem closed_y_ne_zero : closedY k ≠ 0 := by
  have nonzero : fibreY (0 : k) ≠ 0 := by
    simpa using fibreY_ne_constant (0 : k) (0 : k)
  intro zero
  apply nonzero
  apply IsFractionRing.injective (CurveRing (0 : k)) (ClosedFunctionField k)
  simpa only [closedY, map_zero] using zero

theorem closed_x_ne_zero : closedX k ≠ 0 := by
  intro zero
  have equation : closedY k ^ 2 = 0 := by
    simpa [zero] using closed_equation k
  exact (pow_ne_zero 2 (closed_y_ne_zero k)) equation

private theorem inverted_equation :
    (closedY k / closedX k ^ 3) ^ 2 =
      ((branchPolynomial (0 : k)).map (closedConstants k)).eval (-1 / closedX k) := by
  simpa [branchPolynomial] using
    CommonOpenCoordinates.inversion_preserves_curve (closedX k) (closedY k)
      (closed_x_ne_zero k) (closed_equation k)

/-- Evaluation of the original coordinate algebra at the reciprocal chart. -/
def inversionCurveMap : CurveRing (0 : k) →+* ClosedFunctionField k :=
  evaluateDoubleCover (closedConstants k) (branchPolynomial (0 : k))
    (-1 / closedX k) (closedY k / closedX k ^ 3) (inverted_equation k)

theorem inversion_curve_x :
    inversionCurveMap k (fibreX (0 : k)) = -1 / closedX k := by
  simp [inversionCurveMap, evaluateDoubleCover, evalPoint, doubleCoverMap, fibreX]

theorem inversion_curve_y :
    inversionCurveMap k (fibreY (0 : k)) = closedY k / closedX k ^ 3 := by
  simp [inversionCurveMap, evaluateDoubleCover, evalPoint, doubleCoverMap, fibreY]

theorem inversion_curve_constant (a : k) :
    inversionCurveMap k (constantMap (0 : k) a) = closedConstants k a := by
  simp [inversionCurveMap, evaluateDoubleCover, evalPoint, doubleCoverMap, constantMap]

theorem inversion_curve_injective : Function.Injective (inversionCurveMap k) := by
  have : IsDomain (doubleCover (branchPolynomial (0 : k))) :=
    NoZeroDivisors.to_isDomain (CurveRing (0 : k))
  let : Algebra k (ClosedFunctionField k) := (closedConstants k).toAlgebra
  have original : Transcendental k (closedX k) :=
    fraction_abscissa_transcendental (F := ClosedFunctionField k)
      (branchPolynomial (0 : k))
  have reciprocal : Transcendental k (-1 / closedX k) := by
    simpa using reciprocal_abscissa_transcendental (closedX k) (0 : k) (-1 : k)
      original (neg_ne_zero.mpr one_ne_zero)
  apply evaluate_double_cover_injective (closedConstants k) (branchPolynomial (0 : k))
    (-1 / closedX k) (closedY k / closedX k ^ 3) (inverted_equation k)
  intro P Q equal
  apply (transcendental_iff_injective.mp reciprocal)
  change P.eval₂ (closedConstants k) (-1 / closedX k) =
    Q.eval₂ (closedConstants k) (-1 / closedX k)
  simpa only [Polynomial.eval_map] using equal

/-- The reciprocal chart gives an actual homomorphism of the fraction field. -/
def inversionHom : ClosedFunctionField k →+* ClosedFunctionField k :=
  IsFractionRing.lift (inversion_curve_injective k)

theorem inversion_hom_x : inversionHom k (closedX k) = -1 / closedX k := by
  change IsFractionRing.lift (inversion_curve_injective k)
    (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreX (0 : k))) = _
  rw [IsFractionRing.lift_algebraMap]
  exact inversion_curve_x k

theorem inversion_hom_y :
    inversionHom k (closedY k) = closedY k / closedX k ^ 3 := by
  change IsFractionRing.lift (inversion_curve_injective k)
    (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreY (0 : k))) = _
  rw [IsFractionRing.lift_algebraMap]
  exact inversion_curve_y k

theorem inversion_hom_constant (a : k) :
    inversionHom k (closedConstants k a) = closedConstants k a := by
  change IsFractionRing.lift (inversion_curve_injective k)
    (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (constantMap (0 : k) a)) = _
  rw [IsFractionRing.lift_algebraMap]
  exact inversion_curve_constant k a

/-- Constants and the two genuine coordinates determine a fraction-field map. -/
theorem closed_field_hom_ext
    (f g : ClosedFunctionField k →+* ClosedFunctionField k)
    (coefficients : ∀ a : k, f (closedConstants k a) = g (closedConstants k a))
    (abscissa : f (closedX k) = g (closedX k))
    (ordinate : f (closedY k) = g (closedY k)) : f = g := by
  have base :
      f.comp (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)) =
        g.comp (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)) :=
    double_cover_hom_ext (branchPolynomial (0 : k)) _ _ coefficients abscissa ordinate
  apply IsFractionRing.ringHom_ext (A := CurveRing (0 : k))
  intro z
  exact RingHom.congr_fun base z

theorem inversion_hom_square_x :
    inversionHom k (inversionHom k (closedX k)) = closedX k := by
  rw [inversion_hom_x, map_div₀, map_neg, map_one, inversion_hom_x]
  exact (CommonOpenCoordinates.inversion_square (closedX k) (closedY k)
    (closed_x_ne_zero k)).1

theorem inversion_hom_square_y :
    inversionHom k (inversionHom k (closedY k)) = -closedY k := by
  rw [inversion_hom_y, map_div₀, map_pow, inversion_hom_y, inversion_hom_x]
  exact (CommonOpenCoordinates.inversion_square (closedX k) (closedY k)
    (closed_x_ne_zero k)).2

theorem inversion_hom_four (z : ClosedFunctionField k) :
    inversionHom k (inversionHom k (inversionHom k (inversionHom k z))) = z := by
  let J := inversionHom k
  have all :
      (J.comp J).comp (J.comp J) = RingHom.id (ClosedFunctionField k) := by
    apply closed_field_hom_ext
    · intro a
      change J (J (J (J (closedConstants k a)))) = closedConstants k a
      simp only [J, inversion_hom_constant]
    · change J (J (J (J (closedX k)))) = closedX k
      simp only [J, inversion_hom_square_x]
    · change J (J (J (J (closedY k)))) = closedY k
      calc
        J (J (J (J (closedY k)))) = J (J (-closedY k)) := by
          rw [inversion_hom_square_y]
        _ = -J (J (closedY k)) := by simp only [map_neg]
        _ = closedY k := by rw [inversion_hom_square_y, neg_neg]
  exact RingHom.congr_fun all z

/-- The fourth-power identity supplies the inverse of the actual reciprocal map. -/
def inversion : ClosedFunctionField k ≃+* ClosedFunctionField k where
  toFun := inversionHom k
  invFun := fun z => inversionHom k (inversionHom k (inversionHom k z))
  left_inv := inversion_hom_four k
  right_inv := inversion_hom_four k
  map_add' := (inversionHom k).map_add
  map_mul' := (inversionHom k).map_mul

theorem inversion_coordinates :
    inversion k (closedX k) = -1 / closedX k ∧
    inversion k (closedY k) = closedY k / closedX k ^ 3 ∧
    ∀ a : k, inversion k (closedConstants k a) = closedConstants k a :=
  ⟨inversion_hom_x k, inversion_hom_y k, inversion_hom_constant k⟩

theorem inversion_order : inversion k ^ 4 = 1 := by
  apply RingEquiv.ext
  intro z
  change inversionHom k (inversionHom k (inversionHom k (inversionHom k z))) = z
  exact inversion_hom_four k z

#print axioms closed_equation
#print axioms closed_y_ne_zero
#print axioms closed_x_ne_zero
#print axioms inversion_curve_injective
#print axioms closed_field_hom_ext
#print axioms inversion_hom_four
#print axioms inversion_coordinates
#print axioms inversion_order

end
end BealCM.FiveFibre.CommonOpen
