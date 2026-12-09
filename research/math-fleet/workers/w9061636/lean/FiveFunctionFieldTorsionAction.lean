import FiveGeometricCurveModel
import FiveGeometricInertiaTorsion
import FiveRegisteredReciprocalFunctions

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen LocalizedTorsion

/-- Actual compatible function-field actions and the registered
integral reduction data construct the geometric common-open action
and its equivariant action on horizontal odd torsion. The localization,
generic faithfulness and both affine squares are derived. -/
theorem function_field_torsion_action
    {R K Ωg Ωc F G : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [Field F] [Algebra K F]
    [Field G] [Algebra Ωg G] [Algebra K G] [IsScalarTower K Ωg G]
    (ψ : F →ₐ[K] G)
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]
    (X Y : F)
    (equation : Y ^ 2 =
      (P.map ((algebraMap K F).comp (algebraMap R K))).eval X)
    (ordinate_nonzero : Y ≠ 0) (transcendental : Transcendental K X)
    (Φ : F ≃+* F) (Ψ : G ≃+* G)
    (compatible : ∀ z, ψ (Φ z) = Ψ (ψ z))
    (σ : R ≃+* R)
    (integral_coefficients : ∀ r,
      Φ (algebraMap K F (algebraMap R K r)) =
        algebraMap K F (algebraMap R K (σ r)))
    (ρ : Ωg ≃+* Ωg)
    (geometric_coefficients : ∀ a, Ψ (algebraMap Ωg G a) = algebraMap Ωg G (ρ a))
    (χ : openChart ((algebraMap K F).comp (algebraMap R K)) X Y ≃+*
      openChart ((algebraMap K F).comp (algebraMap R K)) X Y)
    (restriction : ∀ z,
      ((χ z : openChart ((algebraMap K F).comp (algebraMap R K)) X Y) : F) = Φ z)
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
    (closed_action : closedOpen Ωc ≃+* closedOpen Ωc)
    (closed_action_square :
      reduction.comp χ.toRingHom = closed_action.toRingHom.comp reduction)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, Polynomial.X - C (roots j))
    (p : ℕ) (odd : Odd p) :
    let j := (algebraMap K Ωg).comp (algebraMap R K)
    let S := openChart (algebraMap Ωg G) (ψ X) (ψ Y)
    let H := geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model
    ∃ generic_equation :
        (ψ Y) ^ 2 = ((P.map j).map (algebraMap Ωg G)).eval (ψ X),
      ∃ generic_injective : Function.Injective
        (curveOpenMap (algebraMap Ωg G) (P.map j) (ψ X) (ψ Y) generic_equation),
        ∃ dedekind : IsDedekindDomain S, letI := dedekind
          ∃ generic_action : S ≃+* S,
            ∃ action : powerTorsion H p →* powerTorsion H p,
              (∀ z, ((generic_action z : S) : G) = Ψ z) ∧
              (∀ x,
                classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                  (ψ X) (ψ Y) generic_equation) generic_injective (action x).val.val =
                classEquiv generic_action
                  (classMap (curveOpenMap (algebraMap Ωg G) (P.map j)
                    (ψ X) (ψ Y) generic_equation) generic_injective x.val.val)) ∧
              ∀ x, geometricTorsionSpecialization P monic degree model p (action x) =
                torsionMap (classEquiv closed_action).toMonoidHom p
                  (geometricTorsionSpecialization P monic degree model p x) := by
  let f := (algebraMap K F).comp (algebraMap R K)
  let j := (algebraMap K Ωg).comp (algebraMap R K)
  let c := algebraMap Ωg G
  let q := (algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R)
  have coefficient_square : ψ.toRingHom.comp f = c.comp j := by
    apply RingHom.ext
    intro r
    exact (ψ.commutes (algebraMap R K r)).trans
      (IsScalarTower.algebraMap_apply K Ωg G (algebraMap R K r))
  have generic_equation : (ψ Y) ^ 2 = ((P.map j).map c).eval (ψ X) :=
    curve_equation_geometric_extension ψ.toRingHom f j c coefficient_square
      P X Y equation
  have generic_transcendental : Transcendental Ωg (ψ X) :=
    transcendental_geometric_extension ψ X transcendental
  have generic_faithful : Function.Injective
      (fun Q : Ωg[X] => (Q.map c).eval (ψ X)) := by
    simpa only [Polynomial.eval_map_algebraMap] using
      (transcendental_iff_injective.mp generic_transcendental)
  have faithful : Function.Injective (fun Q : R[X] => (Q.map f).eval X) :=
    embedded_polynomial_injective (algebraMap R K) (IsFractionRing.injective R K)
      X transcendental
  have : IsDomain (doubleCover P) := FormalPicard.odd_chart_domain P degree
  let A := openChart f X Y
  let : Algebra (doubleCover P) A := (curveOpenMap f P X Y equation).toAlgebra
  have : IsLocalization.Away (ycoord P) A :=
    curve_open_localization f P X Y equation ordinate_nonzero faithful
  let S := openChart c (ψ X) (ψ Y)
  have nonzero : ψ Y ≠ 0 := map_ne_zero ψ.toRingHom ordinate_nonzero
  have dedekind : IsDedekindDomain S :=
    curve_open_dedekind c (P.map j) (ψ X) (ψ Y) generic_equation nonzero generic_faithful
  have : IsDedekindDomain S := dedekind
  let affine := curveOpenMap c (P.map j) (ψ X) (ψ Y) generic_equation
  have affine_injective : Function.Injective affine :=
    curve_open_map_injective c (P.map j) (ψ X) (ψ Y) generic_equation generic_faithful
  have localization :
      letI : Algebra (doubleCover (P.map j)) S := affine.toAlgebra
      IsLocalization.Away (ycoord (P.map j)) S :=
    curve_open_localization c (P.map j) (ψ X) (ψ Y)
      generic_equation nonzero generic_faithful
  obtain ⟨generic, generic_action, _injective, image, action_image, action_square⟩ :=
    geometric_common_open_extension ψ.toRingHom f j c coefficient_square X Y
      Φ Ψ compatible χ restriction ρ geometric_coefficients
  have generic_square := curve_open_map_geometric_extension
    ψ.toRingHom f j c coefficient_square P X Y equation generic_equation generic image
  have reduced_model : P.map q = Polynomial.X ^ 5 - Polynomial.X := geometric_residue_model P model
  have closed_square := curve_open_map_closed_reduction q f P reduced_model
    X Y equation reduction closed_coefficients closed_x closed_y
  have coefficients := curve_open_semilinear_coefficients f P X Y equation σ Φ
    integral_coefficients χ restriction
  obtain ⟨action, generic_class, specialization⟩ :=
    geometric_inertia_torsion_action (K := K) (Ωg := Ωg) (Ωc := Ωc)
      P monic degree model generic reduction affine affine_injective localization
        generic_square closed_square σ χ coefficients generic_action closed_action
        action_square closed_action_square roots factor p odd
  exact ⟨generic_equation, affine_injective, dedekind, generic_action, action,
    action_image, generic_class, specialization⟩

#print axioms function_field_torsion_action

end
end BealCM.FiveFibre.GeometricOdd
