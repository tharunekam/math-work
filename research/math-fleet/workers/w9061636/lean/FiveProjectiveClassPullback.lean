import FiveCorrectedIdealPullback
import FiveClassNorm

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]
variable (P : k[X]) [IsDedekindDomain (doubleCover P)]
variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

def correctedIdealClass
    (j : doubleCover P →+* L) (injective : Function.Injective j) :
    (Ideal (doubleCover P))⁰ →* ClassGroup R :=
  (ClassGroup.mk L).comp (correctedIdealPullback (R := R) P j injective)

theorem corrected_ideal_class_principal
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    (a : doubleCover P) (nonzero : a ≠ 0) :
    correctedIdealClass (R := R) P j injective
      ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero (by simpa using nonzero)⟩ = 1 := by
  change ClassGroup.mk L _ = 1
  apply ClassGroup.mk_eq_one_iff.mpr
  refine ⟨⟨j a, ?_⟩⟩
  rw [corrected_ideal_pullback_principal P coefficientMap degree smooth j injective
    coefficients a nonzero, FractionalIdeal.coe_spanSingleton]

/-- The complete principal-relation theorem makes the constructed
point pullback independent of every integral class representative. -/
theorem corrected_ideal_class_respects
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    (I J : (Ideal (doubleCover P))⁰)
    (same : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    correctedIdealClass (R := R) P j injective I =
      correctedIdealClass (R := R) P j injective J := by
  obtain ⟨a, b, nonzeroA, nonzeroB, relation⟩ := ClassGroup.mk0_eq_mk0_iff.mp same
  let A : (Ideal (doubleCover P))⁰ :=
    ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero (by simpa using nonzeroA)⟩
  let B : (Ideal (doubleCover P))⁰ :=
    ⟨Ideal.span {b}, mem_nonZeroDivisors_of_ne_zero (by simpa using nonzeroB)⟩
  have equality : A * I = B * J := Subtype.ext relation
  have image := congrArg (correctedIdealClass (R := R) P j injective) equality
  rw [map_mul, map_mul,
    show correctedIdealClass (R := R) P j injective A = 1 from
      corrected_ideal_class_principal P coefficientMap degree smooth j injective
        coefficients a nonzeroA,
    show correctedIdealClass (R := R) P j injective B = 1 from
      corrected_ideal_class_principal P coefficientMap degree smooth j injective
        coefficients b nonzeroB,
    one_mul, one_mul] at image
  exact image

/-- Genuine pullback of degree-zero projective divisor classes,
represented by the smooth odd curve's actual affine ideal class group. -/
def projectiveClassPullback
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a)) :
    ClassGroup (doubleCover P) →* ClassGroup R := by
  classical
  let representative (D : ClassGroup (doubleCover P)) : (Ideal (doubleCover P))⁰ :=
    Classical.choose (ClassGroup.mk0_surjective D)
  have represents (D : ClassGroup (doubleCover P)) :
      ClassGroup.mk0 (representative D) = D :=
    Classical.choose_spec (ClassGroup.mk0_surjective D)
  let image := correctedIdealClass (R := R) P j injective
  refine
    { toFun := fun D => image (representative D)
      map_one' := ?_
      map_mul' := ?_ }
  · have same :
        ClassGroup.mk0 (representative 1) = ClassGroup.mk0 (1 : (Ideal (doubleCover P))⁰) := by
      rw [represents, map_one]
    exact (corrected_ideal_class_respects P coefficientMap degree smooth j injective
      coefficients _ _ same).trans image.map_one
  · intro D E
    have same :
        ClassGroup.mk0 (representative (D * E)) =
          ClassGroup.mk0 (representative D * representative E) := by
      rw [map_mul, represents, represents, represents]
    exact (corrected_ideal_class_respects P coefficientMap degree smooth j injective
      coefficients _ _ same).trans
      (image.map_mul (representative D) (representative E))

theorem projective_class_pullback_integral
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    (I : (Ideal (doubleCover P))⁰) :
    projectiveClassPullback P coefficientMap degree smooth j injective coefficients
      (ClassGroup.mk0 I) = correctedIdealClass (R := R) P j injective I :=
  corrected_ideal_class_respects P coefficientMap degree smooth j injective coefficients _ I
    (Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 I)))

/-- The actual finite normalization gives a class endomorphism by
complete pullback followed by the genuine relative ideal-class norm. -/
def projectiveClassCorrespondence
    [Algebra (doubleCover P) R] [Module.Finite (doubleCover P) R]
    [Module.IsTorsionFree (doubleCover P) R]
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a)) :
    ClassGroup (doubleCover P) →* ClassGroup (doubleCover P) :=
  (classNorm (doubleCover P) R).comp
    (projectiveClassPullback P coefficientMap degree smooth j injective coefficients)

#print axioms corrected_ideal_class_principal
#print axioms corrected_ideal_class_respects
#print axioms projectiveClassPullback
#print axioms projective_class_pullback_integral
#print axioms projectiveClassCorrespondence

end
end BealCM.FiveFibre.ProjectiveCorrespondence
