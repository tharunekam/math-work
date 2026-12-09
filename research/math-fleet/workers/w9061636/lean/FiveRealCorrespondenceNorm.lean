import FiveRealCorrespondencePolynomials
import Mathlib.Tactic.FieldSimp

namespace BealCM.RealCorrespondence

section PolynomialIdentities
variable {R : Type*} [CommRing R]

def correspondenceLinearCoefficient (A r s v : R) : R :=
  -(r + 1) * v + (r - 3) * s ^ 3 + (r + 5) * A

def denominatorConjugate (A r s v z : R) : R :=
  4 * s ^ 2 * (v + (2 * r - 1) * s ^ 3 - r * A - (1 - r) * s ^ 2 * z) -
    (1 - r) * s ^ 2 * correspondenceLinearCoefficient A r s v

def denominatorNormFactor (A r s v : R) : R :=
  (r - 5) * A + (3 * r + 5) * s ^ 3 + 3 * (r - 1) * v

/-- The actual quadratic norm of the second-projection denominator. -/
theorem denominator_norm (A r s v z : R) (square_root : r ^ 2 = 5)
    (relation : correspondence A r s v z = 0) :
    ordinateDenominator A r s v z * denominatorConjugate A r s v z =
      4 * s ^ 5 * denominatorNormFactor A r s v := by
  dsimp [correspondence] at relation
  dsimp [ordinateDenominator, denominatorConjugate,
    denominatorNormFactor, correspondenceLinearCoefficient]
  linear_combination
    s ^ 2 * (-r * A ^ 2 + (4 * r - 6) * A * s ^ 3 + (r + 1) * A * v +
      (3 * r + 4) * s ^ 6 - (r + 1) * s ^ 3 * v - v ^ 2) * square_root -
    ((1 - r) * s ^ 2) ^ 2 * relation

theorem denominator_difference (A r s v z₁ z₂ : R) :
    ordinateDenominator A r s v z₁ - ordinateDenominator A r s v z₂ =
      (1 - r) * s ^ 2 * (z₁ - z₂) := by
  dsimp [ordinateDenominator]
  ring

end PolynomialIdentities

section FieldIdentities
variable {K : Type*} [Field K]

private theorem four_ne_zero (two : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have factor : (4 : K) = 2 * 2 := by ring
  rw [factor]
  exact mul_ne_zero two two

theorem denominator_nonzero_of_norm (A r s v z : K)
    (two : (2 : K) ≠ 0) (square_root : r ^ 2 = 5)
    (relation : correspondence A r s v z = 0)
    (abscissa_nonzero : s ≠ 0)
    (norm_nonzero : denominatorNormFactor A r s v ≠ 0) :
    ordinateDenominator A r s v z ≠ 0 := by
  have identity := denominator_norm A r s v z square_root relation
  intro zero
  have impossible : (4 : K) * s ^ 5 * denominatorNormFactor A r s v = 0 := by
    rw [← identity, zero, zero_mul]
  exact (mul_ne_zero
    (mul_ne_zero (four_ne_zero two) (pow_ne_zero 5 abscissa_nonzero)) norm_nonzero) impossible

theorem second_ordinate_on_curve_of_norm (A B r s v z : K)
    (two : (2 : K) ≠ 0) (square_root : r ^ 2 = 5)
    (point : v ^ 2 = freyValue A B s)
    (relation : correspondence A r s v z = 0)
    (abscissa_nonzero : s ≠ 0)
    (norm_nonzero : denominatorNormFactor A r s v ≠ 0) :
    (secondOrdinate A B r s v z) ^ 2 = freyValue A B z :=
  second_ordinate_on_curve A B r s v z two square_root point relation abscissa_nonzero
    (denominator_nonzero_of_norm A r s v z two square_root relation
      abscissa_nonzero norm_nonzero)

theorem weighted_denominator_difference (A r s v z₁ z₂ : K)
    (two : (2 : K) ≠ 0) (square_root : r ^ 2 = 5)
    (vieta : 4 * s ^ 2 * (z₁ + z₂) + correspondenceLinearCoefficient A r s v = 0) :
    z₁ * ordinateDenominator A r s v z₁ -
      z₂ * ordinateDenominator A r s v z₂ =
      (1 + r) * s ^ 3 * (z₁ - z₂) := by
  have cleared :
      (4 : K) * (z₁ * ordinateDenominator A r s v z₁ -
        z₂ * ordinateDenominator A r s v z₂ -
        (1 + r) * s ^ 3 * (z₁ - z₂)) = 0 := by
    dsimp [correspondenceLinearCoefficient] at vieta
    dsimp [ordinateDenominator]
    linear_combination
      (z₁ - z₂) * (1 - r) * vieta +
      (z₁ - z₂) * (s ^ 3 + A - v) * square_root
  exact sub_eq_zero.mp ((mul_eq_zero.mp cleared).resolve_left (four_ne_zero two))

/-- The implicit derivative divided by the second ordinate after cancellation. -/
def traceWeight (A r s v z other : K) : K :=
  ordinateDenominator A r s v z / (2 * s ^ 2 * v * (z - other))

private theorem trace_weight_sum (A r s v z₁ z₂ a b : K)
    (two : (2 : K) ≠ 0) (abscissa_nonzero : s ≠ 0)
    (ordinate_nonzero : v ≠ 0) (distinct : z₁ ≠ z₂) :
    a * traceWeight A r s v z₁ z₂ + b * traceWeight A r s v z₂ z₁ =
      (a * ordinateDenominator A r s v z₁ -
        b * ordinateDenominator A r s v z₂) /
      (2 * s ^ 2 * v * (z₁ - z₂)) := by
  dsimp [traceWeight]
  have difference : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr distinct
  have reverse : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr distinct.symm
  field_simp [two, abscissa_nonzero, ordinate_nonzero, difference, reverse]
  <;> ring

theorem constant_form_trace (A r s v z₁ z₂ : K)
    (two : (2 : K) ≠ 0) (abscissa_nonzero : s ≠ 0)
    (ordinate_nonzero : v ≠ 0) (distinct : z₁ ≠ z₂) :
    traceWeight A r s v z₁ z₂ + traceWeight A r s v z₂ z₁ =
      (1 - r) / (2 * v) := by
  have difference : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr distinct
  calc
    _ = (ordinateDenominator A r s v z₁ - ordinateDenominator A r s v z₂) /
        (2 * s ^ 2 * v * (z₁ - z₂)) := by
      simpa only [one_mul] using
        trace_weight_sum A r s v z₁ z₂ 1 1 two abscissa_nonzero ordinate_nonzero distinct
    _ = ((1 - r) * s ^ 2 * (z₁ - z₂)) /
        (2 * s ^ 2 * v * (z₁ - z₂)) := by rw [denominator_difference]
    _ = (1 - r) / (2 * v) := by
      field_simp [two, abscissa_nonzero, ordinate_nonzero, difference]
      <;> ring

theorem linear_form_trace (A r s v z₁ z₂ : K)
    (two : (2 : K) ≠ 0) (square_root : r ^ 2 = 5)
    (abscissa_nonzero : s ≠ 0) (ordinate_nonzero : v ≠ 0) (distinct : z₁ ≠ z₂)
    (vieta : 4 * s ^ 2 * (z₁ + z₂) + correspondenceLinearCoefficient A r s v = 0) :
    z₁ * traceWeight A r s v z₁ z₂ + z₂ * traceWeight A r s v z₂ z₁ =
      (1 + r) * s / (2 * v) := by
  have difference : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr distinct
  calc
    _ = (z₁ * ordinateDenominator A r s v z₁ -
        z₂ * ordinateDenominator A r s v z₂) /
        (2 * s ^ 2 * v * (z₁ - z₂)) :=
      trace_weight_sum A r s v z₁ z₂ z₁ z₂ two abscissa_nonzero ordinate_nonzero distinct
    _ = ((1 + r) * s ^ 3 * (z₁ - z₂)) /
        (2 * s ^ 2 * v * (z₁ - z₂)) := by
      rw [weighted_denominator_difference A r s v z₁ z₂ two square_root vieta]
    _ = (1 + r) * s / (2 * v) := by
      field_simp [two, abscissa_nonzero, ordinate_nonzero, difference]
      <;> ring

end FieldIdentities

#print axioms denominator_norm
#print axioms denominator_difference
#print axioms denominator_nonzero_of_norm
#print axioms second_ordinate_on_curve_of_norm
#print axioms weighted_denominator_difference
#print axioms constant_form_trace
#print axioms linear_form_trace

end BealCM.RealCorrespondence
