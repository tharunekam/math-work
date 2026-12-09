import FiveFixedInfinityModel
import Mathlib.RingTheory.LocalRing.RingHom.Basic

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower
noncomputable section

/-- Inverting the fixed chart at any integral point uses a denominator
with residue one. Both normalized coordinates remain integral and
retain the original closed coordinates. -/
theorem fixed_chart_integral_inverse
    {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) [IsLocalHom red] (A D : Rˣ) (lambda x y : R)
    (redA : red (A : R) = 1) (redD : red (D : R) = 1)
    (redLambda : red lambda = 0) :
    ∃ inverseDenominator : Rˣ,
      (inverseDenominator : R) = (D : R) * (A : R) - lambda * x ∧
      let t := (A : R) * x * (↑inverseDenominator⁻¹ : R)
      let v := (D : R) * (A : R) * y * (↑inverseDenominator⁻¹ : R) ^ 3
      IsUnit ((A : R) + lambda * t) ∧
      (D : R) * (A : R) * t = x * ((A : R) + lambda * t) ∧
      (D : R) ^ 2 * (A : R) ^ 5 * v = y * ((A : R) + lambda * t) ^ 3 ∧
      red t = red x ∧ red v = red y := by
  have denominatorResidue : red ((D : R) * (A : R) - lambda * x) = 1 := by
    rw [map_sub, map_mul, map_mul, redD, redA, redLambda]
    ring
  have denominatorUnit : IsUnit ((D : R) * (A : R) - lambda * x) := by
    apply (isUnit_map_iff red _).mp
    rw [denominatorResidue]
    exact isUnit_one
  obtain ⟨e, value⟩ := denominatorUnit
  let t := (A : R) * x * (↑e⁻¹ : R)
  let v := (D : R) * (A : R) * y * (↑e⁻¹ : R) ^ 3
  let den := (A : R) + lambda * t
  have tMultiple : t * (e : R) = (A : R) * x := by
    dsimp only [t]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have denMultiple : den * (e : R) = (D : R) * (A : R) ^ 2 := by
    dsimp only [den]
    rw [add_mul, mul_assoc, tMultiple, value]
    ring
  have denUnit : IsUnit den := by
    apply isUnit_of_mul_isUnit_left (y := (e : R))
    rw [denMultiple]
    exact D.isUnit.mul (A.isUnit.pow 2)
  have abscissa : (D : R) * (A : R) * t = x * den := by
    rw [value] at tMultiple
    dsimp only [den]
    linear_combination tMultiple
  have vMultiple : v * (e : R) ^ 3 = (D : R) * (A : R) * y := by
    dsimp only [v]
    rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have ordinate : (D : R) ^ 2 * (A : R) ^ 5 * v = y * den ^ 3 := by
    have multiplied :
        ((D : R) ^ 2 * (A : R) ^ 5 * v) * (e : R) ^ 3 =
          (y * den ^ 3) * (e : R) ^ 3 := by
      calc
        _ = (D : R) ^ 2 * (A : R) ^ 5 * (v * (e : R) ^ 3) := by ring
        _ = (D : R) ^ 2 * (A : R) ^ 5 * ((D : R) * (A : R) * y) := by rw [vMultiple]
        _ = y * ((D : R) * (A : R) ^ 2) ^ 3 := by ring
        _ = y * (den * (e : R)) ^ 3 := by rw [denMultiple]
        _ = _ := by ring
    have cancelled := congrArg (fun z : R => z * (↑e⁻¹ : R) ^ 3) multiplied
    simpa only [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one] using cancelled
  have redE : red (e : R) = 1 := by rw [value, denominatorResidue]
  have redInverse : red (↑e⁻¹ : R) = 1 := by
    have identity := congrArg red (Units.mul_inv e)
    simpa only [map_mul, map_one, redE, one_mul] using identity
  refine ⟨e, value, denUnit, abscissa, ordinate, ?_, ?_⟩
  · simp only [t, map_mul, redA, redInverse, one_mul, mul_one]
  · simp only [v, map_mul, map_pow, redD, redA, redInverse,
      one_pow, one_mul, mul_one]

/-- The actual geometric point lies away from the pole of the inverse
fixed-chart coordinate because its integral inverse denominator is a unit. -/
theorem fixed_chart_point_avoids_inverse_pole
    {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    (A D e : Rˣ) (lambda x : R)
    (value : (e : R) = (D : R) * (A : R) - lambda * x)
    (nonzero : f lambda ≠ 0) :
    f x - f ((D : R) * (A : R)) / f lambda ≠ 0 := by
  have equation :
      (f x - f ((D : R) * (A : R)) / f lambda) * f lambda = -f (e : R) := by
    rw [value]
    simp only [map_sub, map_mul]
    field_simp [nonzero]
    ring
  intro zero
  rw [zero, zero_mul] at equation
  exact ((e.isUnit.map f).ne_zero) (neg_eq_zero.mp equation.symm)

/-- Every actual integral branch has nonzero original abscissa and
avoids the exceptional small root. This supplies both finite-target
denominator values in the geometric source fibre. -/
theorem integral_branch_abscissa_units
    {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) [IsLocalHom red]
    (center beta lambda t d exceptional : R)
    (redCenter : red center = red beta) (redBeta : red beta ≠ 0)
    (redLambda : red lambda = 0) (redExceptional : red exceptional = 0) :
    IsUnit (center + lambda * beta * t + lambda * d) ∧
      IsUnit (center + lambda * beta * t + lambda * d - exceptional) := by
  have value : red (center + lambda * beta * t + lambda * d) = red beta := by
    simp only [map_add, map_mul, redCenter, redLambda, zero_mul, add_zero]
  constructor
  · apply (isUnit_map_iff red _).mp
    exact isUnit_iff_ne_zero.mpr (value.trans_ne redBeta)
  · apply (isUnit_map_iff red _).mp
    apply isUnit_iff_ne_zero.mpr
    rw [map_sub, value, redExceptional, sub_zero]
    exact redBeta

#print axioms fixed_chart_integral_inverse
#print axioms fixed_chart_point_avoids_inverse_pole
#print axioms integral_branch_abscissa_units

end
end BealCM.FiveFibre.ProjectiveCorrespondence
