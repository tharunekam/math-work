import FiveGeometricTorsionInjection
import FiveClosedTorsionModule

open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen LocalizedTorsion Polynomial

variable {R K Ωg Ωc : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField R) Ωc]
    (P : R[X]) (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]
    (p : ℕ)

/-- The actual geometric horizontal p-torsion subgroup, in additive notation. -/
abbrev geometricHorizontalTorsion :=
  Additive (powerTorsion
    (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p)

instance geometricHorizontalTorsionZModModule :
    Module (ZMod p) (geometricHorizontalTorsion (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p) :=
  AddCommGroup.zmodModule (fun x => by
    apply Additive.ext
    apply Subtype.ext
    exact x.toMul.property)

/-- Every constructed torsion homomorphism has its canonical linear action. -/
def geometricTorsionLinearAction
    (action : powerTorsion
      (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p →*
      powerTorsion
        (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p) :
    Module.End (ZMod p)
      (geometricHorizontalTorsion (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p) :=
  action.toAdditive.toZModLinearMap p

variable (monic : P.Monic) (degree : P.natDegree = 5)

/-- The actual specialization of horizontal torsion is linear for
its canonical residue-prime scalars. -/
def geometricTorsionLinearSpecialization :
    geometricHorizontalTorsion (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p →ₗ[ZMod p]
      closedTorsion Ωc p :=
  (geometricTorsionSpecialization P monic degree model p).toAdditive.toZModLinearMap p

theorem geometric_torsion_linear_intertwines
    (action : powerTorsion
      (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p →*
      powerTorsion
        (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p)
    (closed_action : closedOpen Ωc ≃+* closedOpen Ωc)
    (equivariance : ∀ x,
      geometricTorsionSpecialization P monic degree model p (action x) =
        torsionMap (classEquiv closed_action).toMonoidHom p
          (geometricTorsionSpecialization P monic degree model p x))
    (x : geometricHorizontalTorsion (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p) :
    geometricTorsionLinearSpecialization P model p monic degree
        (geometricTorsionLinearAction P model p action x) =
      closedTorsionAction Ωc p closed_action
        (geometricTorsionLinearSpecialization P model p monic degree x) := by
  apply Additive.ext
  exact equivariance x.toMul

theorem geometric_torsion_linear_specialization_injective
    (roots : Fin 5 → R)
    (factor : P = ∏ j : Fin 5, X - C (roots j))
    (order_unit : IsUnit (p : R)) (odd : Odd p) :
    Function.Injective (geometricTorsionLinearSpecialization
      (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p monic degree) := by
  intro x y equal
  apply Additive.ext
  apply geometric_torsion_specialization_injective
    P monic degree model roots factor p order_unit odd
  exact congrArg Additive.toMul equal

#print axioms geometricHorizontalTorsion
#print axioms geometricHorizontalTorsionZModModule
#print axioms geometricTorsionLinearAction
#print axioms geometricTorsionLinearSpecialization
#print axioms geometric_torsion_linear_intertwines
#print axioms geometric_torsion_linear_specialization_injective

end
end BealCM.FiveFibre.GeometricOdd
