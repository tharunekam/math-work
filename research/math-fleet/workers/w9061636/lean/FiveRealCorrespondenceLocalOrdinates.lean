import FiveRealCorrespondenceLocalRoots
import FiveRealCorrespondenceDerivative

namespace BealCM.RealCorrespondence

section Integral
variable {R : Type*} [CommRing R]

/-- The ordinate quotient is integral because its remaining denominator is a unit. -/
def integralSecondOrdinate
    (A rho s V d fiveFactor derivativeFactor u : R) (denominator : Rˣ) : R :=
  -V + u * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u *
    (↑denominator⁻¹ : R)

theorem integral_second_ordinate_equation
    (A rho s V d fiveFactor derivativeFactor u : R) (denominator : Rˣ)
    (value : (denominator : R) = 2 * scaledDenominator A rho s V d u) :
    2 * scaledDenominator A rho s V d u *
        (integralSecondOrdinate A rho s V d fiveFactor derivativeFactor u denominator + V) =
      u * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u := by
  rw [← value]
  dsimp [integralSecondOrdinate]
  calc
    _ = (u * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u) *
        ((denominator : R) * (↑denominator⁻¹ : R)) := by ring
    _ = _ := by simp

theorem integral_second_ordinate_numerator
    (A B rho s V d fiveFactor derivativeFactor u : R) (denominator : Rˣ)
    (value : (denominator : R) = 2 * scaledDenominator A rho s V d u)
    (five : (5 : R) = u ^ 8 * fiveFactor)
    (derivative : 3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B = u ^ 8 * derivativeFactor) :
    2 * ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d) *
        (u ^ 5 * integralSecondOrdinate A rho s V d fiveFactor derivativeFactor u denominator) =
      ordinateNumerator A B (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d) := by
  have normalized := integral_second_ordinate_equation
    A rho s V d fiveFactor derivativeFactor u denominator value
  have original := ordinate_scaled_error_identity
    A B rho s V d fiveFactor derivativeFactor u five derivative
  rw [denominator_scaled_identity] at original ⊢
  linear_combination u ^ 7 * normalized - original

/-- The chosen Frey root differs from the Kummer center by a multiple of
five, hence by eight powers of the tame uniformizer. -/
theorem chosen_center_coordinate
    (center beta inverse offset x fiveFactor u : R)
    (near : center = beta + 5 * offset) (unit : beta * inverse = 1)
    (five : (5 : R) = u ^ 8 * fiveFactor) :
    center + u ^ 2 * beta * x =
      beta + u ^ 2 * beta * (x + u ^ 6 * fiveFactor * offset * inverse) := by
  rw [near, five]
  linear_combination -(u ^ 8 * fiveFactor * offset) * unit

theorem chosen_center_derivative
    (A B center beta inverse offset x fiveFactor u : R)
    (near : center = beta + 5 * offset) (unit : beta * inverse = 1)
    (branch : beta ^ 5 = -12 * B) (five : (5 : R) = u ^ 8 * fiveFactor) :
    3 * (center + u ^ 2 * beta * x) ^ 5 +
      15 * A * (center + u ^ 2 * beta * x) ^ 2 + 6 * B =
        u ^ 8 * freyDerivativeFactor A B beta
          (x + u ^ 6 * fiveFactor * offset * inverse) fiveFactor u := by
  rw [chosen_center_coordinate center beta inverse offset x fiveFactor u near unit five]
  exact frey_derivative_scaled A B beta
    (x + u ^ 6 * fiveFactor * offset * inverse) fiveFactor u branch five

end Integral

section Residue
variable {R k : Type*} [CommRing R] [Field k] [CharP k 5]

theorem scaled_root_denominator_unit
    (red : R →+* k) [IsLocalHom red] (A rho s V d fiveFactor u : R)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2)
    (abscissa : red s ≠ 0)
    (relation : scaledCorrespondence A rho s V d fiveFactor u = 0) :
    IsUnit (2 * scaledDenominator A rho s V d u) := by
  have two : (2 : k) ≠ 0 := by
    intro zero
    exact (by norm_num : ¬ (5 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff k 5 2).mp zero)
  have alternatives := scaled_correspondence_two_residues red A rho s V d fiveFactor u
    uniformizer parameter root abscissa (by rw [relation, map_zero])
  have difference : red d ≠ 0 := by
    rcases alternatives with positive | negative
    · rw [positive]
      exact mul_ne_zero two abscissa
    · rw [negative]
      exact neg_ne_zero.mpr (mul_ne_zero two abscissa)
  apply (isUnit_map_iff red _).mp
  apply isUnit_iff_ne_zero.mpr
  rw [map_mul, map_ofNat, scaled_denominator_residue red A rho s V d u uniformizer]
  exact mul_ne_zero two (mul_ne_zero (pow_ne_zero 2 abscissa) difference)

omit [CharP k 5] in
theorem integral_second_ordinate_residue
    (red : R →+* k) (A rho s V d fiveFactor derivativeFactor u : R)
    (denominator : Rˣ) (uniformizer : red u = 0) :
    red (integralSecondOrdinate A rho s V d fiveFactor derivativeFactor u denominator) =
      -(red V) := by
  simp [integralSecondOrdinate, uniformizer]

theorem chosen_center_residue (red : R →+* k)
    (center beta offset x u : R) (near : center = beta + 5 * offset)
    (uniformizer : red u = 0) :
    red (center + u ^ 2 * beta * x) = red beta := by
  have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
  simp [near, map_ofNat, five, uniformizer]

omit [CharP k 5] in
theorem normalized_branch_residue (red : R →+* k)
    (beta inverse x v d W : R) (unit : beta * inverse = 1)
    (abscissa : red d = 2 * red beta ∨ red d = -(2 * red beta))
    (ordinate : red W = -(red (beta ^ 3 * v))) :
    (red (x + d * inverse) = red x + 2 ∨
      red (x + d * inverse) = red x - 2) ∧
    red (W * inverse ^ 3) = -(red v) := by
  have inverse_relation : red beta * red inverse = 1 := by
    simpa only [map_mul, map_one] using congrArg red unit
  constructor
  · rcases abscissa with positive | negative
    · left
      rw [map_add, map_mul, positive]
      calc
        _ = red x + 2 * (red beta * red inverse) := by ring
        _ = _ := by rw [inverse_relation, mul_one]
    · right
      rw [map_add, map_mul, negative]
      calc
        _ = red x - 2 * (red beta * red inverse) := by ring
        _ = _ := by rw [inverse_relation, mul_one]
  · rw [map_mul, map_pow, ordinate, map_mul, map_pow]
    calc
      _ = -(red v) * (red beta * red inverse) ^ 3 := by ring
      _ = _ := by rw [inverse_relation, one_pow, mul_one]

end Residue

#print axioms integral_second_ordinate_equation
#print axioms integral_second_ordinate_numerator
#print axioms chosen_center_coordinate
#print axioms chosen_center_derivative
#print axioms scaled_root_denominator_unit
#print axioms integral_second_ordinate_residue
#print axioms chosen_center_residue
#print axioms normalized_branch_residue

end BealCM.RealCorrespondence
