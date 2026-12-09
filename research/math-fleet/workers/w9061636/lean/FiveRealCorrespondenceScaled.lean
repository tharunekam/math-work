import FiveRealCorrespondencePolynomials
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.NormNum

namespace BealCM.RealCorrespondence

section IntegralIdentities
variable {R : Type*} [CommRing R]

theorem real_root_uniformizer_factor (zeta : R)
    (cyclotomic : zeta ^ 4 + zeta ^ 3 + zeta ^ 2 + zeta + 1 = 0) :
    1 + 2 * (zeta + zeta ^ 4) = (zeta - 1) ^ 2 * zeta * (zeta + 1) := by
  linear_combination cyclotomic

def scaledCorrespondence (A rho s V d fiveFactor u : R) : R :=
  4 * s ^ 2 * d ^ 2 + u ^ 2 * (rho + u ^ 4 * fiveFactor) * s ^ 3 * d +
    2 * rho * s ^ 4 - u ^ 3 * (u ^ 4 * rho + 1) * V * d - 2 * u * s * V +
    u ^ 2 * (rho + u ^ 4 * fiveFactor) * A * d +
    (4 * rho + 2 * u ^ 4 * fiveFactor) * A * s

def scaledDenominator (A rho s V d u : R) : R :=
  u ^ 3 * V + u ^ 2 * rho * (s ^ 3 - A) + (1 - u ^ 4 * rho) * s ^ 2 * d

theorem correspondence_scaled_identity (A rho s V d fiveFactor u : R)
    (five : (5 : R) = u ^ 8 * fiveFactor) :
    correspondence A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d) =
      u ^ 4 * scaledCorrespondence A rho s V d fiveFactor u := by
  dsimp [correspondence, scaledCorrespondence]
  linear_combination (u ^ 2 * d * (s ^ 3 + A) + 2 * A * s) * five

theorem denominator_scaled_identity (A rho s V d u : R) :
    ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d) =
      u ^ 2 * scaledDenominator A rho s V d u := by
  dsimp [ordinateDenominator, scaledDenominator]
  ring

def scaledOrdinateError (A rho s V d fiveFactor derivativeFactor u : R) : R :=
  u ^ 5 * fiveFactor * (1 - u ^ 4 * rho) * s ^ 3 * V -
    u ^ 7 * fiveFactor * (1 + u ^ 4 * rho) * s ^ 2 * d * V -
    8 * u * s * d ^ 2 * V + u ^ 2 * (3 - u ^ 4 * rho) * V ^ 2 -
    u ^ 5 * fiveFactor * (1 + u ^ 4 * rho) * A * V +
    derivativeFactor * (2 * s + (1 + u ^ 4 * rho) * u ^ 2 * d)

theorem ordinate_scaled_error_identity
    (A B rho s V d fiveFactor derivativeFactor u : R)
    (five : (5 : R) = u ^ 8 * fiveFactor)
    (derivative : 3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B = u ^ 8 * derivativeFactor) :
    ordinateNumerator A B (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d) +
      2 * ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V)
        (s + u ^ 2 * d) * (u ^ 5 * V) =
      u ^ 8 * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u := by
  dsimp [ordinateNumerator, ordinateDenominator, scaledOrdinateError]
  linear_combination
    (u ^ 5 * V * ((1 - u ^ 4 * rho) * s ^ 3 -
      u ^ 2 * (1 + u ^ 4 * rho) * s ^ 2 * d - (1 + u ^ 4 * rho) * A)) * five +
    (2 * s + (1 + u ^ 4 * rho) * u ^ 2 * d) * derivative

end IntegralIdentities

section Residue
variable {R k : Type*} [CommRing R] [Field k] [CharP k 5]

theorem scaled_correspondence_residue (red : R →+* k)
    (A rho s V d fiveFactor u : R)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2) :
    red (scaledCorrespondence A rho s V d fiveFactor u) =
      4 * (red s) ^ 2 * (red d - 2 * red s) * (red d + 2 * red s) := by
  have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
  simp [scaledCorrespondence, map_ofNat, uniformizer, parameter, root]
  linear_combination 4 * (red s) ^ 4 * five

theorem scaled_correspondence_two_residues (red : R →+* k)
    (A rho s V d fiveFactor u : R)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2)
    (abscissa_nonzero : red s ≠ 0)
    (relation : red (scaledCorrespondence A rho s V d fiveFactor u) = 0) :
    red d = 2 * red s ∨ red d = -(2 * red s) := by
  have four : (4 : k) ≠ 0 := by
    intro zero
    have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
    have impossible : (1 : k) = 0 := by linear_combination five - zero
    exact one_ne_zero impossible
  have product :
      (4 * (red s) ^ 2) * ((red d - 2 * red s) * (red d + 2 * red s)) = 0 := by
    rw [← mul_assoc]
    exact (scaled_correspondence_residue red A rho s V d fiveFactor u
      uniformizer parameter root).symm.trans relation
  have factors := (mul_eq_zero.mp product).resolve_left
    (mul_ne_zero four (pow_ne_zero 2 abscissa_nonzero))
  exact (mul_eq_zero.mp factors).elim
    (fun zero => Or.inl (sub_eq_zero.mp zero))
    (fun zero => Or.inr (add_eq_zero_iff_eq_neg.mp zero))

end Residue

section Reduction
variable {R k : Type*} [CommRing R] [Field k]

theorem scaled_denominator_residue (red : R →+* k)
    (A rho s V d u : R) (uniformizer : red u = 0) :
    red (scaledDenominator A rho s V d u) = (red s) ^ 2 * red d := by
  simp [scaledDenominator, uniformizer]

theorem normalized_ordinate_residue (red : R →+* k)
    (u h W V error : R) (uniformizer : red u = 0)
    (two : (2 : k) ≠ 0) (denominator : red h ≠ 0)
    (identity : 2 * h * (W + V) = u * error) :
    red W = -(red V) := by
  have product : 2 * red h * (red W + red V) = 0 := by
    simpa only [map_mul, map_add, map_ofNat, uniformizer, zero_mul] using
      congrArg red identity
  exact add_eq_zero_iff_eq_neg.mp
    ((mul_eq_zero.mp product).resolve_left (mul_ne_zero two denominator))

end Reduction

section Field
variable {K : Type*} [Field K]

theorem normalized_ordinate_error
    (A B rho s V d fiveFactor derivativeFactor u W : K)
    (five : (5 : K) = u ^ 8 * fiveFactor)
    (derivative : 3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B = u ^ 8 * derivativeFactor)
    (uniformizer : u ≠ 0) (two : (2 : K) ≠ 0)
    (unit_denominator : scaledDenominator A rho s V d u ≠ 0)
    (coordinate : secondOrdinate A B (u ^ 4 * rho) s (u ^ 5 * V)
      (s + u ^ 2 * d) = u ^ 5 * W) :
    2 * scaledDenominator A rho s V d u * (W + V) =
      u * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u := by
  let H := ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d)
  let M := ordinateNumerator A B (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d)
  have denominator : 2 * H ≠ 0 := by
    dsimp [H]
    rw [denominator_scaled_identity]
    exact mul_ne_zero two (mul_ne_zero (pow_ne_zero 2 uniformizer) unit_denominator)
  have numerator : M = (u ^ 5 * W) * (2 * H) := by
    apply (div_eq_iff denominator).mp
    exact coordinate
  apply mul_left_cancel₀ (pow_ne_zero 7 uniformizer)
  calc
    u ^ 7 * (2 * scaledDenominator A rho s V d u * (W + V)) =
        M + 2 * H * (u ^ 5 * V) := by
      rw [numerator]
      dsimp [H]
      rw [denominator_scaled_identity]
      ring
    _ = u ^ 8 * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u :=
      ordinate_scaled_error_identity A B rho s V d fiveFactor derivativeFactor u five derivative
    _ = u ^ 7 *
        (u * scaledOrdinateError A rho s V d fiveFactor derivativeFactor u) := by ring

end Field

#print axioms real_root_uniformizer_factor
#print axioms correspondence_scaled_identity
#print axioms denominator_scaled_identity
#print axioms ordinate_scaled_error_identity
#print axioms scaled_correspondence_residue
#print axioms scaled_correspondence_two_residues
#print axioms scaled_denominator_residue
#print axioms normalized_ordinate_residue
#print axioms normalized_ordinate_error

end BealCM.RealCorrespondence
