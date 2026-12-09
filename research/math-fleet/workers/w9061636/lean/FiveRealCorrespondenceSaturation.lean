import FiveRealCorrespondenceBoundary

namespace BealCM.RealCorrespondence

section Saturation
variable {R : Type*} [CommRing R]

/-- Removing the boundary factor from the affine relation on the curve. -/
def saturatedCorrespondence (A B r s v z : R) : R :=
  (v + r * A) *
    (4 * s * z ^ 2 + (r - 3) * s ^ 2 * z +
      (r - 1) * v + (r - 1) * s ^ 3 + (3 * r + 5) * A) -
    (r + 1) * (12 * B + 10 * A * s ^ 2 + s ^ 5) * z

theorem saturated_relation_identity (A B r s v z : R)
    (square_root : r ^ 2 = 5) (point : v ^ 2 = freyValue A B s) :
    (v + r * A) * correspondence A r s v z =
      s * saturatedCorrespondence A B r s v z := by
  dsimp [correspondence, saturatedCorrespondence, freyValue] at *
  linear_combination -(r + 1) * z * point + A * z * (A - v) * square_root

theorem saturated_boundary_value (A B r z : R) (square_root : r ^ 2 = 5) :
    saturatedCorrespondence A B r 0 (r * A) z =
      4 * (r + 1) * (5 * A ^ 2 - 3 * B * z) := by
  dsimp [saturatedCorrespondence]
  linear_combination 2 * (r + 2) * A ^ 2 * square_root

theorem conjugate_boundary_correspondence (A r z : R) (square_root : r ^ 2 = 5) :
    correspondence A r 0 (-r * A) z = 2 * r * (r + 1) * A * z := by
  dsimp [correspondence]
  linear_combination -(A * z) * square_root

theorem conjugate_boundary_denominator (A r z : R) :
    ordinateDenominator A r 0 (-r * A) z = -(2 * r * A) := by
  dsimp [ordinateDenominator]
  ring

theorem conjugate_boundary_numerator (A B r : R) (square_root : r ^ 2 = 5) :
    ordinateNumerator A B r 0 (-r * A) 0 = 20 * A ^ 2 := by
  dsimp [ordinateNumerator]
  linear_combination (4 - r) * A ^ 2 * square_root

theorem saturated_relation_of_generic [IsDomain R] (A B r s v z : R)
    (square_root : r ^ 2 = 5) (point : v ^ 2 = freyValue A B s)
    (relation : correspondence A r s v z = 0) (abscissa_nonzero : s ≠ 0) :
    saturatedCorrespondence A B r s v z = 0 := by
  have identity := saturated_relation_identity A B r s v z square_root point
  rw [relation, mul_zero] at identity
  exact (mul_eq_zero.mp identity.symm).resolve_left abscissa_nonzero

theorem generic_correspondence_iff_saturated [IsDomain R] (A B r s v z : R)
    (square_root : r ^ 2 = 5) (point : v ^ 2 = freyValue A B s)
    (abscissa_nonzero : s ≠ 0) (boundary_sum_nonzero : v + r * A ≠ 0) :
    correspondence A r s v z = 0 ↔ saturatedCorrespondence A B r s v z = 0 := by
  constructor
  · intro relation
    exact saturated_relation_of_generic A B r s v z square_root point relation
      abscissa_nonzero
  · intro relation
    have identity := saturated_relation_identity A B r s v z square_root point
    rw [relation, mul_zero] at identity
    exact (mul_eq_zero.mp identity).resolve_left boundary_sum_nonzero

/-- Every finite boundary point of the saturated relation obeys this equation. -/
theorem saturated_boundary_necessary [IsDomain R] [CharZero R] (A B r z : R)
    (square_root : r ^ 2 = 5)
    (relation : saturatedCorrespondence A B r 0 (r * A) z = 0) :
    3 * B * z = 5 * A ^ 2 := by
  have root_plus_one : r + 1 ≠ 0 := by
    intro zero
    have root_value : r = -1 := by linear_combination zero
    rw [root_value] at square_root
    norm_num at square_root
  have factor_nonzero : (4 : R) * (r + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) root_plus_one
  rw [saturated_boundary_value A B r z square_root] at relation
  exact (sub_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left factor_nonzero)).symm

theorem conjugate_boundary_abscissa [IsDomain R] [CharZero R] (A r z : R)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    (relation : correspondence A r 0 (-r * A) z = 0) :
    z = 0 := by
  have root_nonzero : r ≠ 0 := by
    intro zero
    rw [zero] at square_root
    norm_num at square_root
  have root_plus_one : r + 1 ≠ 0 := by
    intro zero
    have root_value : r = -1 := by linear_combination zero
    rw [root_value] at square_root
    norm_num at square_root
  have factor_nonzero : (2 : R) * r * (r + 1) * A ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) root_nonzero) root_plus_one)
      parameter_nonzero
  rw [conjugate_boundary_correspondence A r z square_root] at relation
  exact (mul_eq_zero.mp relation).resolve_left factor_nonzero

end Saturation

theorem saturated_finite_boundary_abscissa
    {K : Type*} [Field K] [CharZero K] (A B r z : K)
    (square_root : r ^ 2 = 5) (second_parameter_nonzero : B ≠ 0)
    (relation : saturatedCorrespondence A B r 0 (r * A) z = 0) :
    z = 5 * A ^ 2 / (3 * B) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) second_parameter_nonzero)).2
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    saturated_boundary_necessary A B r z square_root relation

theorem conjugate_boundary_second_ordinate
    {K : Type*} [Field K] [CharZero K] (A B r : K)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0) :
    secondOrdinate A B r 0 (-r * A) 0 = -r * A := by
  have root_nonzero : r ≠ 0 := by
    intro zero
    rw [zero] at square_root
    norm_num at square_root
  have denominator : (2 : K) * ordinateDenominator A r 0 (-r * A) 0 ≠ 0 := by
    rw [conjugate_boundary_denominator]
    exact mul_ne_zero (by norm_num)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) root_nonzero)
        parameter_nonzero))
  rw [secondOrdinate]
  apply (div_eq_iff denominator).2
  dsimp [ordinateNumerator, ordinateDenominator]
  linear_combination -(r * A ^ 2) * square_root

#print axioms saturated_relation_identity
#print axioms saturated_boundary_value
#print axioms conjugate_boundary_correspondence
#print axioms conjugate_boundary_denominator
#print axioms conjugate_boundary_numerator
#print axioms saturated_relation_of_generic
#print axioms generic_correspondence_iff_saturated
#print axioms saturated_boundary_necessary
#print axioms conjugate_boundary_abscissa
#print axioms saturated_finite_boundary_abscissa
#print axioms conjugate_boundary_second_ordinate

end BealCM.RealCorrespondence
