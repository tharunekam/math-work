import FiveFiniteAffineTorsionCoordinates

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Every principal-power generator in a finite collection, together
with all point coordinates, descends to the same actual finite field.
Each separate torsion relation is retained with its specified exponent. -/
theorem finite_geometric_affine_torsion_families {K Ω ν : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Fintype ν] (ι : ν → Type*) [∀ j, Fintype (ι j)]
    (P : K[X]) (u v : ∀ j, ι j → Ω)
    (points : ∀ j i, (v j i) ^ 2 =
      (P.map (algebraMap K Ω)).eval (u j i))
    (exponent : ν → ℕ)
    (principal : ∀ j,
      ((∏ i, pointIdeal (P.map (algebraMap K Ω)) (u j i) (v j i)) ^
        exponent j).IsPrincipal) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      ∃ u' v' : ∀ j, ι j → F,
        (∀ j i, (u' j i : Ω) = u j i) ∧
        (∀ j i, (v' j i : Ω) = v j i) ∧
        (∀ j i, (v' j i) ^ 2 =
          (P.map (algebraMap K F)).eval (u' j i)) ∧
        ∀ j, ((∏ i, pointIdeal (P.map (algebraMap K F)) (u' j i) (v' j i)) ^
          exponent j).IsPrincipal := by
  classical
  let Q := P.map (algebraMap K Ω)
  let J (j : ν) := (∏ i, pointIdeal Q (u j i) (v j i)) ^ exponent j
  choose coefficients descend using fun j =>
    finite_support_for_affine_principality Q (J j) (principal j)
  let support := Finset.univ.biUnion coefficients
  let U : Sigma ι → Ω := fun z => u z.1 z.2
  let V : Sigma ι → Ω := fun z => v z.1 z.2
  have all_points (z : Sigma ι) :
      (V z) ^ 2 = (P.map (algebraMap K Ω)).eval (U z) := points z.1 z.2
  obtain ⟨F, finite, a, b, abscissae, ordinates, point_relations, captured⟩ :=
    finite_generic_point_coordinates P U V all_points support
  let u' : ∀ j, ι j → F := fun j i => a ⟨j, i⟩
  let v' : ∀ j, ι j → F := fun j i => b ⟨j, i⟩
  let PF := P.map (algebraMap K F)
  have polynomial : PF.map F.val.toRingHom = Q := by
    dsimp [PF, Q]
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact F.val.commutes r
  refine ⟨F, finite, u', v',
    (fun j i => abscissae ⟨j, i⟩),
    (fun j i => ordinates ⟨j, i⟩),
    (fun j i => point_relations ⟨j, i⟩), ?_⟩
  intro j
  let I := ∏ i, pointIdeal PF (u' j i) (v' j i)
  have matching :
      I.map (doubleCoverMap F.val.toRingHom PF Q polynomial) =
        ∏ i, pointIdeal Q (u j i) (v j i) := by
    rw [point_product_basechange]
    simp only [u', v', abscissae, ordinates]
  refine descend j F F.val.toRingHom PF polynomial (I ^ exponent j) ?_ ?_
  · rw [Ideal.map_pow, matching]
  · intro coefficient member
    apply captured coefficient
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, member⟩

#print axioms finite_geometric_affine_torsion_families

end
end BealCM.FiveFibre.GeometricOdd
