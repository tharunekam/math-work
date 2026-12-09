import FiveSplitQuadraticNormalization
import FiveRealCorrespondencePolynomials

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open BealCM.RealCorrespondence
noncomputable section

/-- The two actual roots of a specialized Frey correspondence determine
the complete monic fibre and make its local discriminant a unit. -/
theorem correspondence_split_fibre
    {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) [IsLocalHom red]
    (a root s v : R) (leading : Rˣ)
    (leading_value : (leading : R) = 4 * s ^ 2)
    (z₀ z₁ : k) (distinct : z₀ ≠ z₁)
    (first : correspondence (red a) (red root) (red s) (red v) z₀ = 0)
    (second : correspondence (red a) (red root) (red s) (red v) z₁ = 0) :
    let b := (↑leading⁻¹ : R) *
      (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a)
    let c := (↑leading⁻¹ : R) *
      ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s)
    red b = -(z₀ + z₁) ∧ red c = z₀ * z₁ ∧
      (X ^ 2 + C b * X + C c).map red = (X - C z₀) * (X - C z₁) ∧
      IsUnit (b ^ 2 - 4 * c) := by
  let B := -(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a
  let C₀ := (root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s
  let b := (↑leading⁻¹ : R) * B
  let c := (↑leading⁻¹ : R) * C₀
  have cancel (t : R) :
      red (leading : R) * red ((↑leading⁻¹ : R) * t) = red t := by
    rw [← _root_.map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have leading_residue : red (leading : R) = 4 * (red s) ^ 2 := by
    rw [leading_value, _root_.map_mul, _root_.map_pow, _root_.map_ofNat]
  have normalized (z : k)
      (relation : correspondence (red a) (red root) (red s) (red v) z = 0) :
      z ^ 2 + red b * z + red c = 0 := by
    have multiple :
        red (leading : R) * (z ^ 2 + red b * z + red c) = 0 := by
      calc
        _ = red (leading : R) * z ^ 2 +
            (red (leading : R) * red b) * z + red (leading : R) * red c := by ring
        _ = 4 * (red s) ^ 2 * z ^ 2 + red B * z + red C₀ := by
          rw [show red (leading : R) * red b = red B from cancel B,
            show red (leading : R) * red c = red C₀ from cancel C₀,
            leading_residue]
        _ = correspondence (red a) (red root) (red s) (red v) z := by
          simp only [B, C₀, correspondence, _root_.map_add, _root_.map_sub,
            _root_.map_neg, _root_.map_mul, _root_.map_pow, _root_.map_one,
            _root_.map_ofNat]
        _ = 0 := relation
    exact (mul_eq_zero.mp multiple).resolve_left ((leading.isUnit.map red).ne_zero)
  have first_root := normalized z₀ first
  have second_root := normalized z₁ second
  have product : (z₀ - z₁) * (z₀ + z₁ + red b) = 0 := by
    linear_combination first_root - second_root
  have sum_zero : z₀ + z₁ + red b = 0 :=
    (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct)
  have linear : red b = -(z₀ + z₁) := by linear_combination sum_zero
  have constant : red c = z₀ * z₁ := by
    linear_combination first_root - z₀ * sum_zero
  have split : (X ^ 2 + C b * X + C c).map red =
      (X - C z₀) * (X - C z₁) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, linear, constant, _root_.map_neg, _root_.map_add, _root_.map_mul]
    ring
  exact ⟨linear, constant, split,
    quadratic_discriminant_unit_of_split_fibre red b c z₀ z₁ split distinct⟩

#print axioms correspondence_split_fibre

end
end BealCM.FiveFibre.ProjectiveCorrespondence
