import FiveCommonOpenReductionTransport
import FiveClosedInversionOpen
import FiveOddDomain

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

theorem closed_polynomials_injective (k : Type*) [Field k] :
    Function.Injective (fun P : k[X] =>
      (P.map (closedConstants k)).eval (closedX k)) := by
  letI : Algebra k (ClosedFunctionField k) := (closedConstants k).toAlgebra
  have transcendental : Transcendental k (closedX k) :=
    fraction_abscissa_transcendental (F := ClosedFunctionField k)
      (branchPolynomial (0 : k))
  simpa only [Polynomial.eval_map_algebraMap] using
    (transcendental_iff_injective.mp transcendental)

/-- The actual generic common open reduces to the specific closed
common open carrying the constructed inversion and inertia actions. -/
theorem actual_closed_coefficient_map {R k F : Type*}
    [CommRing R] [IsDomain R] [Field k] [Field F]
    (red : R →+* k)
    (P : R[X]) (degree : P.natDegree = 5) (reduced : P.map red = X ^ 5 - X)
    (f : R →+* F) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (faithful : Function.Injective (fun U : R[X] => (U.map f).eval X)) :
    ∃ q : openChart f X Y →+* closedOpen k,
      (Function.Surjective red → Function.Surjective q) ∧
      (∀ r, q (coefficientMap f X Y r) =
        coefficientMap (closedConstants k) (closedX k) (closedY k) (red r)) ∧
      q (abscissa f X Y) =
        abscissa (closedConstants k) (closedX k) (closedY k) ∧
      q ⟨Y, ordinate_mem f X Y⟩ = ⟨closedY k,
        ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩ := by
  haveI : IsDomain (doubleCover P) := FormalPicard.odd_chart_domain P degree
  have closed_polynomial : P.map red = branchPolynomial (0 : k) := by
    simpa [branchPolynomial] using reduced
  have closed_curve : closedY k ^ 2 =
      ((branchPolynomial (0 : k)).map (closedConstants k)).eval (closedX k) := by
    simpa [branchPolynomial] using closed_equation k
  exact common_open_coefficient_map red P (branchPolynomial (0 : k))
    closed_polynomial f (closedConstants k) X Y (closedX k) (closedY k)
    equation nonzero faithful closed_curve (closed_y_ne_zero k)
    (closed_polynomials_injective k)

/-- The actual generic common open reduces onto the specific closed
common open carrying the constructed inversion and inertia actions. -/
theorem actual_closed_reduction {R k F : Type*}
    [CommRing R] [IsDomain R] [Field k] [Field F]
    (red : R →+* k) (surjective : Function.Surjective red)
    (P : R[X]) (degree : P.natDegree = 5) (reduced : P.map red = X ^ 5 - X)
    (f : R →+* F) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (faithful : Function.Injective (fun U : R[X] => (U.map f).eval X)) :
    ∃ q : openChart f X Y →+* closedOpen k,
      Function.Surjective q ∧
      (∀ r, q (coefficientMap f X Y r) =
        coefficientMap (closedConstants k) (closedX k) (closedY k) (red r)) ∧
      q (abscissa f X Y) =
        abscissa (closedConstants k) (closedX k) (closedY k) ∧
      q ⟨Y, ordinate_mem f X Y⟩ = ⟨closedY k,
        ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩ := by
  obtain ⟨q, onto, coefficients, x_coordinate, y_coordinate⟩ :=
    actual_closed_coefficient_map red P degree reduced f X Y equation nonzero faithful
  exact ⟨q, onto surjective, coefficients, x_coordinate, y_coordinate⟩

#print axioms closed_polynomials_injective
#print axioms actual_closed_coefficient_map
#print axioms actual_closed_reduction
end
end BealCM.FiveFibre.CommonOpen
