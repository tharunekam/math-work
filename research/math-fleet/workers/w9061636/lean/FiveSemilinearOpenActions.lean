import FiveCommonOpenAction
import FiveOddCoordinateTransport

namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open OddCoordinateTransport
open scoped BigOperators

variable {R F : Type*} [CommRing R] [Field F]

/-- The actual wild semilinear action restricts to the common open.
The branch equation constructs its invertible denominator. -/
theorem reciprocal_wild_action (f : R →+* F) (σ : R ≃+* R) (ρ : F ≃+* F)
    (coefficients : ∀ r, ρ (f r) = f (σ r))
    (z L d : Rˣ) (roots : Fin 5 → R)
    (fifth : (z : R) ^ 5 = 1) (pole : (d : R) * roots 1 = L)
    (x v : F) (nonzero_x : x ≠ 0) (nonzero_v : v ≠ 0)
    (action_x : ρ x = f (z : R) ^ 4 * (x - f (d : R)))
    (action_v : ρ v = f (z : R) ^ 2 * v)
    (curve : (chartY (f (L : R)) x v) ^ 2 =
      ∏ j : Fin 5, chartX (f (L : R)) x - f (roots j))
    (n : ℕ) (positive : 0 < n) (order : ρ ^ n = 1) :
    let X := chartX (f (L : R)) x
    let Y := chartY (f (L : R)) x v
    ∃ D : (openChart f X Y)ˣ,
      ∃ χ : openChart f X Y ≃+* openChart f X Y,
        ((D : openChart f X Y) : F) = f (L : R) - f (d : R) * X ∧
        (∀ t, ((χ t : openChart f X Y) : F) = ρ t) ∧
        ρ X = f (z * Units.map σ.toRingHom L : Rˣ) * X /
          ((D : openChart f X Y) : F) ∧
        ρ Y = f ((Units.map σ.toRingHom L) ^ 2 * L : Rˣ) * Y /
          ((D : openChart f X Y) : F) ^ 3 := by
  let X := chartX (f (L : R)) x
  let Y := chartY (f (L : R)) x v
  have nonzero_L : f (L : R) ≠ 0 := (L.isUnit.map f).ne_zero
  have nonzero_Y : Y ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 nonzero_L) nonzero_v) (pow_ne_zero 3 nonzero_x)
  have shifted : x - f (d : R) ≠ 0 := by
    intro zero
    have moved : ρ x = ρ 0 := by rw [action_x, zero, mul_zero, map_zero]
    exact nonzero_x (ρ.injective moved)
  have fifth_F : f (z : R) ^ 5 = 1 := by
    simpa only [map_pow, map_one] using congrArg f fifth
  obtain ⟨D, denominator⟩ := branch_pole_unit f X Y nonzero_Y roots curve
    (L : R) d 1 pole
  obtain ⟨wild_x, wild_y⟩ := wild_coordinates ρ (f (z : R)) (f (L : R))
    x v (f (d : R)) fifth_F nonzero_L nonzero_x shifted action_x action_v
  let A : Rˣ := z * Units.map σ.toRingHom L
  let C : Rˣ := (Units.map σ.toRingHom L) ^ 2 * L
  have valueA : f (A : R) = f (z : R) * ρ (f (L : R)) := by
    simp [A, coefficients]
  have valueC : f (C : R) = ρ (f (L : R)) ^ 2 * f (L : R) := by
    simp [C, coefficients]
  have xaction : ρ X = f (A : R) * X / ((D : openChart f X Y) : F) := by
    rw [valueA, denominator]
    exact wild_x
  have yaction : ρ Y = f (C : R) * Y / ((D : openChart f X Y) : F) ^ 3 := by
    rw [valueC, denominator]
    exact wild_y
  obtain ⟨χ, restriction⟩ := rational_action f X Y nonzero_Y σ ρ coefficients
    A C D xaction yaction n positive order
  exact ⟨D, χ, denominator, restriction, xaction, yaction⟩

/-- The tame semilinear action restricts to the same common open. Its
denominator is the actual coefficient unit L. -/
theorem reciprocal_tame_action (f : R →+* F) (σ : R ≃+* R) (ρ : F ≃+* F)
    (coefficients : ∀ r, ρ (f r) = f (σ r))
    (z i L : Rˣ) (fifth : (z : R) ^ 5 = 1)
    (x v : F) (nonzero_x : x ≠ 0) (nonzero_v : v ≠ 0)
    (action_x : ρ x = -f (z : R) * x)
    (action_v : ρ v = -f (i : R) * v)
    (n : ℕ) (positive : 0 < n) (order : ρ ^ n = 1) :
    let X := chartX (f (L : R)) x
    let Y := chartY (f (L : R)) x v
    ∃ D : (openChart f X Y)ˣ,
      ∃ χ : openChart f X Y ≃+* openChart f X Y,
        ((D : openChart f X Y) : F) = f (L : R) ∧
        (∀ t, ((χ t : openChart f X Y) : F) = ρ t) ∧
        ρ X = f (-(z ^ 4 * Units.map σ.toRingHom L) : Rˣ) * X /
          ((D : openChart f X Y) : F) ∧
        ρ Y = f (i * z ^ 2 * (Units.map σ.toRingHom L) ^ 2 * L : Rˣ) * Y /
          ((D : openChart f X Y) : F) ^ 3 := by
  let X := chartX (f (L : R)) x
  let Y := chartY (f (L : R)) x v
  have nonzero_L : f (L : R) ≠ 0 := (L.isUnit.map f).ne_zero
  have nonzero_Y : Y ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 nonzero_L) nonzero_v) (pow_ne_zero 3 nonzero_x)
  have fifth_F : f (z : R) ^ 5 = 1 := by
    simpa only [map_pow, map_one] using congrArg f fifth
  let D : (openChart f X Y)ˣ := Units.map (coefficientMap f X Y) L
  have denominator : ((D : openChart f X Y) : F) = f (L : R) := rfl
  obtain ⟨tame_x, tame_y⟩ := tame_coordinates ρ (f (z : R)) (f (i : R))
    (f (L : R)) x v fifth_F nonzero_L nonzero_x action_x action_v
  let A : Rˣ := -(z ^ 4 * Units.map σ.toRingHom L)
  let C : Rˣ := i * z ^ 2 * (Units.map σ.toRingHom L) ^ 2 * L
  have valueA : f (A : R) = -f (z : R) ^ 4 * ρ (f (L : R)) := by
    simp [A, coefficients]
  have valueC : f (C : R) =
      f (i : R) * f (z : R) ^ 2 * ρ (f (L : R)) ^ 2 * f (L : R) := by
    simp [C, coefficients]
  have xaction : ρ X = f (A : R) * X / ((D : openChart f X Y) : F) := by
    rw [valueA, denominator]
    exact tame_x
  have yaction : ρ Y = f (C : R) * Y / ((D : openChart f X Y) : F) ^ 3 := by
    rw [valueC, denominator, tame_y]
    field_simp [nonzero_L]
    ring
  obtain ⟨χ, restriction⟩ := rational_action f X Y nonzero_Y σ ρ coefficients
    A C D xaction yaction n positive order
  exact ⟨D, χ, denominator, restriction, xaction, yaction⟩

#print axioms reciprocal_wild_action
#print axioms reciprocal_tame_action
end
end BealCM.FiveFibre.CommonOpen
