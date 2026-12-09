import FiveClosedPointSupport
import FiveFiniteResidueSupport

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen InertiaSupport

/-- A genuine geometrically principal closed point product becomes principal over the actual
residue field of one finite complete coefficient extension. -/
theorem complete_closed_point_principality
    {B E Ω ι : Type*}
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField B)]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E]
    [Field Ω] [Algebra (IsLocalRing.ResidueField B) Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic (IsLocalRing.ResidueField B) Ω]
    [Fintype ι] (u v : ι → IsLocalRing.ResidueField B)
    (geometric :
      ((∏ index, pointIdeal (branchPolynomial (0 : Ω))
        (algebraMap (IsLocalRing.ResidueField B) Ω (u index))
        (algebraMap (IsLocalRing.ResidueField B) Ω (v index))).map
          (closedCurveMap Ω)).IsPrincipal) :
    ∃ P : B[X], P.Monic ∧
      ∃ irreducible_fraction : Irreducible (P.map (algebraMap B E)),
        letI : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
        let L := AdjoinRoot (P.map (algebraMap B E))
        let C := integralClosure B L
        ∃ dvr : IsDiscreteValuationRing C, letI := dvr
          ∃ faithful : FaithfulSMul B C, letI := faithful
            FiniteDimensional E L ∧ IsFractionRing C L ∧
            IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite B C ∧
            ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField C))
              (algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (u index))
              (algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (v index))).map
                (closedCurveMap (IsLocalRing.ResidueField C))).IsPrincipal := by
  obtain ⟨coefficients, descend⟩ :=
    closed_point_product_principal_after_realization u v geometric
  obtain ⟨P, monic, irreducible_fraction, result⟩ :=
    finite_coefficients_complete_lift (B := B) (E := E) coefficients
  have : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
  let L := AdjoinRoot (P.map (algebraMap B E))
  let C := integralClosure B L
  obtain ⟨dvr, result⟩ := result
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨faithful, finite_extension, fraction, complete, finite,
    reduction, local_reduction, compatible, realized⟩ := result
  have : FaithfulSMul B C := faithful
  have : Module.Finite B C := finite
  have : IsLocalHom reduction := local_reduction
  exact ⟨P, monic, irreducible_fraction, dvr, faithful,
    finite_extension, fraction, complete, finite,
    descend C reduction compatible realized⟩

#print axioms complete_closed_point_principality

end
end BealCM.FiveFibre.GeometricOdd
