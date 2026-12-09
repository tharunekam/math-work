import FiveActualReciprocalEquation
import FiveOddCoordinateTransport

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

variable {R F : Type*} [CommRing R] [Field F]

theorem map_sextic (f : R →+* F) (u a : R) :
    (sextic u a).map f = sextic (f u) (f a) := by
  simp [sextic]

/-- The same chosen integral sextic factorization gives the pointed
function equation after any coefficient embedding. -/
theorem mapped_normalized_equation
    (f : R →+* F) (u a r₀ rs lambda b bi η : R)
    (r D : Fin 5 → R) (A : Rˣ)
    (inverse : b * bi = 1) (square : η ^ 2 = lambda) (nonzero : f lambda ≠ 0)
    (differences : ∀ j, lambda * D j = r j - r₀)
    (factor : sextic u a = (X - C rs) * ∏ j : Fin 5, X - C (r j))
    (valueA : (A : R) = (r₀ - rs) * bi)
    (U W : F) (original : W ^ 2 = (sextic (f u) (f a)).eval U) :
    (W / f (η ^ 5 * b ^ 3)) ^ 2 =
      (affineBranch (f (A : R)) (f lambda) (fun j => f (D j * bi))).eval
        ((U - f r₀) / f (lambda * b)) := by
  have inverseF : f b * f bi = 1 := by rw [← map_mul, inverse, map_one]
  have squareF : f η ^ 2 = f lambda := by rw [← map_pow, square]
  have differencesF (j : Fin 5) : f lambda * f (D j) = f (r j) - f r₀ := by
    rw [← map_mul, differences, map_sub]
  have factorF : sextic (f u) (f a) =
      (X - C (f rs)) * ∏ j : Fin 5, X - C (f (r j)) := by
    rw [← map_sextic f u a, factor]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_prod]
  have equation := normalized_function_equation (f u) (f a) (f r₀) (f rs)
    (f lambda) (f b) (f bi) (f η) (fun j => f (r j)) (fun j => f (D j))
    inverseF squareF nonzero differencesF factorF U W original
  simpa only [← map_pow, ← map_mul, ← map_sub, ← valueA] using equation

/-- The integral odd polynomial is the equation of the actual reciprocal
functions in every coefficient extension. -/
theorem mapped_odd_equation
    (f : R →+* F) (u a r₀ rs lambda b bi η : R)
    (r D : Fin 5 → R) (A : Rˣ) (V : Fin 4 → Rˣ)
    (inverse : b * bi = 1) (square : η ^ 2 = lambda) (nonzero : f lambda ≠ 0)
    (differences : ∀ j, lambda * D j = r j - r₀)
    (factor : sextic u a = (X - C rs) * ∏ j : Fin 5, X - C (r j))
    (valueA : (A : R) = (r₀ - rs) * bi) (zeroD : D 0 = 0)
    (valueV : ∀ j, (V j : R) = D j.succ * bi)
    (U W : F) (original : W ^ 2 = (sextic (f u) (f a)).eval U)
    (pointed_nonzero : (U - f r₀) / f (lambda * b) ≠ 0) :
    let x := (U - f r₀) / f (lambda * b)
    let v := W / f (η ^ 5 * b ^ 3)
    let L := f (oddScale A V : R)
    (L ^ 2 * v / x ^ 3) ^ 2 = ((oddBranch lambda A V).map f).eval (L / x) := by
  let x := (U - f r₀) / f (lambda * b)
  let v := W / f (η ^ 5 * b ^ 3)
  have affine := mapped_normalized_equation f u a r₀ rs lambda b bi η r D A
    inverse square nonzero differences factor valueA U W original
  have zeroE : f (D 0 * bi) = 0 := by rw [zeroD, zero_mul, map_zero]
  have otherE (j : Fin 4) : f (D j.succ * bi) = (Units.map f (V j) : F) := by
    rw [← valueV]
    rfl
  have equation := reciprocal_function_equation (f lambda) (Units.map f A)
    (fun j => f (D j * bi)) (fun j => Units.map f (V j))
    zeroE otherE x v pointed_nonzero affine
  simpa only [← map_oddScale f A V, ← map_oddBranch f lambda A V] using equation

#print axioms map_sextic
#print axioms mapped_normalized_equation
#print axioms mapped_odd_equation
end
end BealCM.FiveFibre.IntegralTower
