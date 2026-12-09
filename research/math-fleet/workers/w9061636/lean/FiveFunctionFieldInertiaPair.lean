import FiveFunctionFieldTorsionAction
import FiveGeometricInertiaRelations

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen LocalizedTorsion

/-- A pair of actual function-field actions, integral restrictions and
closed reduction squares constructs both geometric torsion operators
with their generic restrictions and all three inertia identities. -/
theorem function_field_inertia_pair
    {R K Ωg Ωc F G : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField R) Ωc]
    [Field F] [Algebra K F]
    [Field G] [Algebra Ωg G] [Algebra K G] [IsScalarTower K Ωg G]
    (ψ : F →ₐ[K] G)
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = Polynomial.X ^ 5 - Polynomial.X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]
    (X Y : F)
    (equation : Y ^ 2 =
      (P.map ((algebraMap K F).comp (algebraMap R K))).eval X)
    (ordinate_nonzero : Y ≠ 0) (transcendental : Transcendental K X)
    (ΦT ΦQ : F ≃+* F) (ΨT ΨQ : G ≃+* G)
    (compatibleT : ∀ z, ψ (ΦT z) = ΨT (ψ z))
    (compatibleQ : ∀ z, ψ (ΦQ z) = ΨQ (ψ z))
    (σT σQ : R ≃+* R)
    (integralT : ∀ r,
      ΦT (algebraMap K F (algebraMap R K r)) =
        algebraMap K F (algebraMap R K (σT r)))
    (integralQ : ∀ r,
      ΦQ (algebraMap K F (algebraMap R K r)) =
        algebraMap K F (algebraMap R K (σQ r)))
    (ρT ρQ : Ωg ≃+* Ωg)
    (geometricT : ∀ a, ΨT (algebraMap Ωg G a) = algebraMap Ωg G (ρT a))
    (geometricQ : ∀ a, ΨQ (algebraMap Ωg G a) = algebraMap Ωg G (ρQ a))
    (χT χQ : openChart ((algebraMap K F).comp (algebraMap R K)) X Y ≃+*
      openChart ((algebraMap K F).comp (algebraMap R K)) X Y)
    (restrictionT : ∀ z,
      ((χT z : openChart ((algebraMap K F).comp (algebraMap R K)) X Y) : F) = ΦT z)
    (restrictionQ : ∀ z,
      ((χQ z : openChart ((algebraMap K F).comp (algebraMap R K)) X Y) : F) = ΦQ z)
    (reduction : openChart ((algebraMap K F).comp (algebraMap R K)) X Y →+*
      closedOpen Ωc)
    (closed_coefficients : ∀ r,
      reduction (coefficientMap ((algebraMap K F).comp (algebraMap R K)) X Y r) =
        coefficientMap (closedConstants Ωc) (closedX Ωc) (closedY Ωc)
          (algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R r)))
    (closed_x :
      reduction (abscissa ((algebraMap K F).comp (algebraMap R K)) X Y) =
        abscissa (closedConstants Ωc) (closedX Ωc) (closedY Ωc))
    (closed_y :
      reduction ⟨Y, ordinate_mem ((algebraMap K F).comp (algebraMap R K)) X Y⟩ =
        ⟨closedY Ωc, ordinate_mem (closedConstants Ωc) (closedX Ωc) (closedY Ωc)⟩)
    (i : Ωc) (square : i ^ 2 = -1)
    (closedT : reduction.comp χT.toRingHom =
      (conjugatedWildOpen Ωc).toRingHom.comp reduction)
    (closedQ : reduction.comp χQ.toRingHom =
      (conjugatedTameOpen Ωc i square).toRingHom.comp reduction)
    (roots : Fin 5 → R)
    (factor : P = ∏ j : Fin 5, Polynomial.X - C (roots j))
    (p : ℕ) (order_unit : IsUnit (p : R)) (odd : Odd p) :
    let j := (algebraMap K Ωg).comp (algebraMap R K)
    let S := openChart (algebraMap Ωg G) (ψ X) (ψ Y)
    let H := geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model
    ∃ generic_equation :
        (ψ Y) ^ 2 = ((P.map j).map (algebraMap Ωg G)).eval (ψ X),
      ∃ generic_injective : Function.Injective
        (curveOpenMap (algebraMap Ωg G) (P.map j) (ψ X) (ψ Y) generic_equation),
        ∃ dedekind : IsDedekindDomain S, letI := dedekind
          ∃ genericT genericQ : S ≃+* S,
            ∃ wild tame : powerTorsion H p →* powerTorsion H p,
              (∀ z, ((genericT z : S) : G) = ΨT z) ∧
              (∀ z, ((genericQ z : S) : G) = ΨQ z) ∧
              (∀ x,
                classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                  (ψ X) (ψ Y) generic_equation) generic_injective (wild x).val.val =
                classEquiv genericT
                  (classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                    (ψ X) (ψ Y) generic_equation) generic_injective x.val.val)) ∧
              (∀ x,
                classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                  (ψ X) (ψ Y) generic_equation) generic_injective (tame x).val.val =
                classEquiv genericQ
                  (classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                    (ψ X) (ψ Y) generic_equation) generic_injective x.val.val)) ∧
              (∀ x, geometricTorsionSpecialization P monic degree model p (wild x) =
                torsionMap (classEquiv (conjugatedWildOpen Ωc)).toMonoidHom p
                  (geometricTorsionSpecialization P monic degree model p x)) ∧
              (∀ x, geometricTorsionSpecialization P monic degree model p (tame x) =
                torsionMap (classEquiv (conjugatedTameOpen Ωc i square)).toMonoidHom p
                  (geometricTorsionSpecialization P monic degree model p x)) ∧
              let T := geometricTorsionLinearAction P model p wild
              let Q := geometricTorsionLinearAction P model p tame
              T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0 ∧ T * Q * T = Q ∧ Q ^ 2 = -1 := by
  obtain ⟨generic_equation, generic_injective, dedekind, genericT, wild,
    restrictT, classT, specializeT⟩ :=
    function_field_torsion_action ψ P monic degree model X Y equation
      ordinate_nonzero transcendental ΦT ΨT compatibleT σT integralT ρT geometricT
      χT restrictionT reduction closed_coefficients closed_x closed_y
      (conjugatedWildOpen Ωc) closedT roots factor p odd
  have : IsDedekindDomain
      (openChart (algebraMap Ωg G) (ψ X) (ψ Y)) := dedekind
  obtain ⟨_equationQ, _injectiveQ, _dedekindQ, genericQ, tame,
    restrictQ, classQ, specializeQ⟩ :=
    function_field_torsion_action ψ P monic degree model X Y equation
      ordinate_nonzero transcendental ΦQ ΨQ compatibleQ σQ integralQ ρQ geometricQ
      χQ restrictionQ reduction closed_coefficients closed_x closed_y
      (conjugatedTameOpen Ωc i square) closedQ roots factor p odd
  have relations := geometric_torsion_operator_relations P monic degree model
    roots factor p order_unit odd i square wild tame specializeT specializeQ
  exact ⟨generic_equation, generic_injective, dedekind, genericT, genericQ, wild, tame,
    restrictT, restrictQ, classT, classQ, specializeT, specializeQ, relations⟩

#print axioms function_field_inertia_pair

end
end BealCM.FiveFibre.GeometricOdd
