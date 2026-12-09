import FiveFixedInfinityModel
import FiveAffineCurveRestriction

namespace BealCM.FiveFibre.IntegralTower

open GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- The fractional change of coordinates has integral affine coefficients
when its denominator transforms by a unit. -/
theorem fixed_infinity_affine_coordinates
    {K : Type*} [Field K]
    (A D At Dt lambda lambdat l m q d t v : K)
    (nonzeroA : A ≠ 0) (nonzeroD : D ≠ 0) (nonzeroQ : q ≠ 0)
    (denominator : A + lambda * t ≠ 0)
    (centre : At = q * A + lambdat * l * d)
    (scale : q * lambda = lambdat * l) :
    Dt * At * (l * (t - d)) / (At + lambdat * (l * (t - d))) =
        -(Dt * At * l * d) / (q * A) +
          (Dt * At ^ 2 * l / (D * q ^ 2 * A ^ 2)) *
            (D * A * t / (A + lambda * t)) ∧
      Dt ^ 2 * At ^ 5 * (m * v) / (At + lambdat * (l * (t - d))) ^ 3 =
        (Dt ^ 2 * At ^ 5 * m / (D ^ 2 * A ^ 5 * q ^ 3)) *
          (D ^ 2 * A ^ 5 * v / (A + lambda * t) ^ 3) := by
  have transformedA : At = q * (A + lambda * d) := by
    rw [centre, ← scale]
    ring
  have transformedDenominator :
      At + lambdat * (l * (t - d)) = q * (A + lambda * t) := by
    calc
      _ = At + (lambdat * l) * (t - d) := by ring
      _ = _ := by rw [← scale, transformedA]; ring
  rw [transformedDenominator]
  constructor
  · rw [transformedA]
    field_simp [nonzeroA, nonzeroD, nonzeroQ, denominator]
    ring
  · field_simp [nonzeroA, nonzeroD, nonzeroQ, denominator]
    ring

theorem map_unit_inverse
    {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (u : Rˣ) :
    f (↑u⁻¹ : R) = (f (u : R))⁻¹ := by
  have nonzero : f (u : R) ≠ 0 := (u.isUnit.map f).ne_zero
  apply (mul_left_cancel₀ nonzero)
  rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ nonzero]

def fixedActionTranslation {R : Type*} [CommRing R]
    (sigma : R ≃+* R) (A D l q : Rˣ) (d : R) : R :=
  -(sigma (D : R) * sigma (A : R) * (l : R) * d) * (↑(q * A)⁻¹ : R)

def fixedActionXMultiplier {R : Type*} [CommRing R]
    (sigma : R ≃+* R) (A D l q : Rˣ) : Rˣ :=
  Units.map sigma.toRingHom D * (Units.map sigma.toRingHom A) ^ 2 * l *
    (D * q ^ 2 * A ^ 2)⁻¹

def fixedActionYMultiplier {R : Type*} [CommRing R]
    (sigma : R ≃+* R) (A D m q : Rˣ) : Rˣ :=
  (Units.map sigma.toRingHom D) ^ 2 * (Units.map sigma.toRingHom A) ^ 5 * m *
    (D ^ 2 * A ^ 5 * q ^ 3)⁻¹

/-- Actual unit coefficients of the integral model map to the affine
coefficients obtained in its function field. -/
theorem fixed_action_coefficient_images
    {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (sigma : R ≃+* R)
    (A D l m q : Rˣ) (d : R) :
    f (fixedActionTranslation sigma A D l q d) =
        -(f (sigma (D : R)) * f (sigma (A : R)) * f (l : R) * f d) /
          (f (q : R) * f (A : R)) ∧
      f (fixedActionXMultiplier sigma A D l q : R) =
        f (sigma (D : R)) * f (sigma (A : R)) ^ 2 * f (l : R) /
          (f (D : R) * f (q : R) ^ 2 * f (A : R) ^ 2) ∧
      f (fixedActionYMultiplier sigma A D m q : R) =
        f (sigma (D : R)) ^ 2 * f (sigma (A : R)) ^ 5 * f (m : R) /
          (f (D : R) ^ 2 * f (A : R) ^ 5 * f (q : R) ^ 3) := by
  constructor
  · change f (-(sigma (D : R) * sigma (A : R) * (l : R) * d) *
      (↑(q * A)⁻¹ : R)) = _
    rw [map_mul, map_unit_inverse]
    simp only [Units.val_mul, map_mul, map_neg, div_eq_mul_inv]
  constructor
  · change f ((sigma (D : R) * sigma (A : R) ^ 2 * (l : R)) *
      (↑(D * q ^ 2 * A ^ 2)⁻¹ : R)) = _
    rw [map_mul, map_unit_inverse]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, div_eq_mul_inv]
  · change f ((sigma (D : R) ^ 2 * sigma (A : R) ^ 5 * (m : R)) *
      (↑(D ^ 2 * A ^ 5 * q ^ 3)⁻¹ : R)) = _
    rw [map_mul, map_unit_inverse]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, div_eq_mul_inv]

/-- The actual coefficient action on the original normalized coordinates
produces an affine action over the integral coefficient ring. -/
theorem fixed_infinity_integral_coordinate_action
    {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (sigma : R ≃+* R) (Phi : K ≃+* K)
    (coefficients : ∀ a, Phi (f a) = f (sigma a))
    (A D l m q : Rˣ) (lambda d : R) (t v : K)
    (denominator : f (A : R) + f lambda * t ≠ 0)
    (centre : sigma (A : R) = (q : R) * (A : R) + sigma lambda * (l : R) * d)
    (scale : (q : R) * lambda = sigma lambda * (l : R))
    (abscissa : Phi t = f (l : R) * (t - f d))
    (ordinate : Phi v = f (m : R) * v) :
    let X := f (D : R) * f (A : R) * t / (f (A : R) + f lambda * t)
    let Y := f (D : R) ^ 2 * f (A : R) ^ 5 * v /
      (f (A : R) + f lambda * t) ^ 3
    Phi X = f (fixedActionTranslation sigma A D l q d) +
        f (fixedActionXMultiplier sigma A D l q : R) * X ∧
      Phi Y = f (fixedActionYMultiplier sigma A D m q : R) * Y := by
  obtain ⟨translation, multiplierX, multiplierY⟩ :=
    fixed_action_coefficient_images f sigma A D l m q d
  have mappedCentre : f (sigma (A : R)) =
      f (q : R) * f (A : R) + f (sigma lambda) * f (l : R) * f d := by
    simpa only [map_add, map_mul] using congrArg f centre
  have mappedScale : f (q : R) * f lambda = f (sigma lambda) * f (l : R) := by
    simpa only [map_mul] using congrArg f scale
  have identities := fixed_infinity_affine_coordinates
    (f (A : R)) (f (D : R)) (f (sigma (A : R))) (f (sigma (D : R)))
    (f lambda) (f (sigma lambda)) (f (l : R)) (f (m : R)) (f (q : R))
    (f d) t v (A.isUnit.map f).ne_zero (D.isUnit.map f).ne_zero
    (q.isUnit.map f).ne_zero denominator mappedCentre mappedScale
  dsimp only
  simp only [map_div₀, map_mul, map_pow, map_add, coefficients, abscissa, ordinate]
  rw [translation, multiplierX, multiplierY]
  exact identities

/-- Inertia preserves the reductions of the model units, so the affine
coefficients have the original translation and reflection reductions. -/
theorem fixed_action_coefficient_reduction
    {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (sigma : R ≃+* R)
    (inertia : ∀ a, red (sigma a) = red a)
    (A D l m q : Rˣ) (d : R)
    (redA : red (A : R) = 1) (redD : red (D : R) = 1)
    (redQ : red (q : R) = 1) :
    red (fixedActionTranslation sigma A D l q d) = -red (l : R) * red d ∧
      red (fixedActionXMultiplier sigma A D l q : R) = red (l : R) ∧
      red (fixedActionYMultiplier sigma A D m q : R) = red (m : R) := by
  obtain ⟨translation, multiplierX, multiplierY⟩ :=
    fixed_action_coefficient_images red sigma A D l m q d
  rw [translation, multiplierX, multiplierY]
  simp only [inertia, redA, redD, redQ, one_pow, one_mul, mul_one, div_one, neg_mul]

#print axioms fixed_infinity_affine_coordinates
#print axioms map_unit_inverse
#print axioms fixed_action_coefficient_images
#print axioms fixed_infinity_integral_coordinate_action
#print axioms fixed_action_coefficient_reduction

end
end BealCM.FiveFibre.IntegralTower
