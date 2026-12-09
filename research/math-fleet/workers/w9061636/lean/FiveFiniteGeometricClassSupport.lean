import FiveCurveClassPointRepresentatives
import FiveGeometricGoodFamilies

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Any finite collection of full geometric affine torsion classes
has representatives over one actual finite complete coefficient order.
Every original class and its own exponent relation are preserved. -/
theorem finite_geometric_torsion_class_support
    {R K Ω ν : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    [Fintype ν]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R)
    (factor : P = Finset.univ.prod (fun j : Fin 5 => X - C (roots j)))
    (exponent : ν → ℕ) :
    let PΩ := (P.map (algebraMap R K)).map (algebraMap K Ω)
    letI := geometric_split_model_dedekind (K := K) (Ω := Ω) P model roots factor
    ∀ D : ν → ClassGroup (doubleCover PΩ),
      (∀ j, (D j) ^ exponent j = 1) →
      ∃ (count : ν → ℕ) (F : IntermediateField K Ω), FiniteDimensional K F ∧
        letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
        let B := integralClosure R F
        ∃ Q : (Σ j : ν, Fin (count j)) → B[X],
          (∀ j, (Q j).Monic) ∧
          let L := ((Finset.univ.prod Q).map (algebraMap B F)).SplittingField
          letI : Algebra B L := ((algebraMap F L).comp (algebraMap B F)).toAlgebra
          letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
          let C := integralClosure B L
          letI : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
          let PC := P.map (algebraMap R C)
          ∃ dvr : IsDiscreteValuationRing C, letI := dvr
            IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
            Module.Finite R C ∧ FaithfulSMul R C ∧ FiniteDimensional K L ∧
            (∀ r : R, algebraMap C L (algebraMap R C r) =
              algebraMap K L (algebraMap R K r)) ∧
            ∃ embedding : L →ₐ[K] Ω,
              (PC.map (algebraMap C L)).map embedding.toRingHom = PΩ ∧
              ∀ j, ∃ family : GoodPointFamily PC,
                (Finset.univ.prod (fun i : Fin family.count =>
                  pointIdeal (PC.map (algebraMap C L))
                    (algebraMap C L (family.abscissae i))
                    (algebraMap C L (family.ordinates i))) ^ exponent j).IsPrincipal ∧
                pointProductClass PΩ
                  (fun i => embedding (algebraMap C L (family.abscissae i)))
                  (fun i => embedding (algebraMap C L (family.ordinates i))) = D j := by
  classical
  let PΩ := (P.map (algebraMap R K)).map (algebraMap K Ω)
  have : IsDedekindDomain (doubleCover PΩ) :=
    geometric_split_model_dedekind (K := K) (Ω := Ω) P model roots factor
  intro D torsion
  obtain ⟨count, x, y, points, power, represents⟩ :=
    curve_torsion_point_families PΩ D exponent torsion
  obtain ⟨F, finite, Q, qmonic, dvr, fraction, complete, finite_order,
      faithful, finite_ground, coefficient_square, embedding, polynomial, families⟩ :=
    geometric_affine_torsion_good_families (fun j => Fin (count j))
      P monic degree model roots factor x y points exponent power
  refine ⟨count, F, finite, Q, qmonic, dvr, fraction, complete, finite_order,
    faithful, finite_ground, coefficient_square, embedding, polynomial, ?_⟩
  intro j
  obtain ⟨family, family_power, same⟩ := families j
  exact ⟨family, family_power, same.symm.trans (represents j)⟩

#print axioms finite_geometric_torsion_class_support

end
end BealCM.FiveFibre.GeometricOdd
