import FiveRegisteredSextic
import FiveSimpleBranchDomain
import FiveCurveCoefficientAction

open Polynomial
namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open IntegralTower

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The signed integer Frey coefficients are fixed by every coefficient
field automorphism. -/
def registeredCoefficientSymmetry {R : Type*} [CommRing R]
    (y k : ℤ) (σ : R ≃+* R) :
    coefficientStabilizer (sextic (k : R) (-12 * (y : R))) :=
  ⟨σ, by simp [sextic]⟩

/-- The concrete registered sextic has a simple branch after every
injective embedding of its coefficient order. Its quadratic coordinate
ring therefore has an actual fraction field. -/
theorem registered_original_curve_domain (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {E : Type*} [CommRing E] [IsDomain E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f) :
    IsDomain (doubleCover (sextic (k : E) (-12 * (y : E)))) := by
  let a := -12 * (y : ℤ_[5])
  obtain ⟨s, r, D, factor, small, clustered, beta, _, _, _, _⟩ :=
    registered_full_sextic y k hc
  have cast (n : ℤ) : f (constant a (n : ℤ_[5])) = (n : E) := by
    change f (constantHom a (n : ℤ_[5])) = _
    simp
  have parameter : f (constant a a) = -12 * (y : E) := by
    change f (constantHom a (-12 * (y : ℤ_[5]))) = _
    simp
  have mapped :
      sextic (k : E) (-12 * (y : E)) =
        (X - C (f (constant a s))) * ∏ j : Fin 5, X - C (f (r j)) := by
    calc
      _ = (sextic (constant a (k : ℤ_[5])) (constant a a)).map f := by
        simp [sextic, cast, parameter]
      _ = _ := by rw [factor]; simp
  rw [mapped]
  apply FormalPicard.separated_sextic_domain
  intro j h
  have eq := congrArg (residue a) (injective h)
  rw [small, clustered] at eq
  exact beta eq.symm

#print axioms registeredCoefficientSymmetry
#print axioms registered_original_curve_domain
end
end BealCM.FiveFibre.InertiaSupport
