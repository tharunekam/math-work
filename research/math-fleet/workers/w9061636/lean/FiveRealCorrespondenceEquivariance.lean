import FiveRealCorrespondenceAction

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
open BealCM.FiveFibre.InertiaSupport
noncomputable section

variable {K : Type*} [Field K]

theorem correspondence_coefficient_coordinates [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_root : σ.val r = r) :
    let F := FractionRing (doubleCover P)
    let L := AdjoinRoot (functionCorrespondencePolynomial P A r)
    let j := (algebraMap F L).comp (algebraMap (doubleCover P) F)
    let γ := correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
    γ (j (xcoord P)) = j (xcoord P) ∧
    γ (j (ycoord P)) = j (ycoord P) ∧
    ∀ c : K, γ (j (scalar P c)) = j (scalar P (σ.val c)) := by
  obtain ⟨abscissa, ordinate, constants⟩ := coefficient_function_coordinates P σ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RingHom.comp_apply]
    rw [correspondence_coefficient_first_projection, abscissa]
  · dsimp only [RingHom.comp_apply]
    rw [correspondence_coefficient_first_projection, ordinate]
  · intro c
    dsimp only [RingHom.comp_apply]
    rw [correspondence_coefficient_first_projection, constants]

theorem correspondence_coefficient_second_ordinate [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    [Fact (Irreducible (functionCorrespondencePolynomial P A r))]
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_ordinate_parameter : σ.val B = B) (fixed_root : σ.val r = r) :
    let F := FractionRing (doubleCover P)
    let L := AdjoinRoot (functionCorrespondencePolynomial P A r)
    let j := (algebraMap F L).comp (algebraMap (doubleCover P) F)
    let γ := correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
    let w := secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P))
      (AdjoinRoot.root (functionCorrespondencePolynomial P A r))
    γ w = w := by
  let F := FractionRing (doubleCover P)
  let L := AdjoinRoot (functionCorrespondencePolynomial P A r)
  let j := (algebraMap F L).comp (algebraMap (doubleCover P) F)
  let γ := correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
  obtain ⟨abscissa, ordinate, constants⟩ :=
    correspondence_coefficient_coordinates P A r σ fixed_parameter fixed_root
  have root := correspondence_coefficient_root P A r σ fixed_parameter fixed_root
  simpa only [abscissa, ordinate, constants, fixed_parameter,
    fixed_ordinate_parameter, fixed_root, root] using
      second_ordinate_naturality γ.toRingHom
        (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
        (j (xcoord P)) (j (ycoord P))
        (AdjoinRoot.root (functionCorrespondencePolynomial P A r))

/-- Both maps of the actual correspondence commute with coefficient
automorphisms fixing the Frey parameters and the chosen square root. -/
theorem correspondence_second_projection_equivariant [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    [Fact (Irreducible (functionCorrespondencePolynomial P A r))]
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_ordinate_parameter : σ.val B = B) (fixed_root : σ.val r = r) :
    let F := FractionRing (doubleCover P)
    let L := AdjoinRoot (functionCorrespondencePolynomial P A r)
    let j₀ := algebraMap (doubleCover P) F
    let j := (algebraMap F L).comp j₀
    let γ := correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
    ∀ ψ : F →+* L,
      (∀ c : K, ψ (j₀ (scalar P c)) = j (scalar P c)) →
      ψ (j₀ (xcoord P)) = AdjoinRoot.root (functionCorrespondencePolynomial P A r) →
      ψ (j₀ (ycoord P)) =
        secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
          (j (xcoord P)) (j (ycoord P))
          (AdjoinRoot.root (functionCorrespondencePolynomial P A r)) →
      γ.toRingHom.comp ψ = ψ.comp (coefficientFunctionFieldAction P σ).toRingHom := by
  dsimp only
  intro ψ constants abscissa ordinate
  obtain ⟨source_abscissa, source_ordinate, source_constants⟩ :=
    coefficient_function_coordinates P σ
  obtain ⟨_, _, lifted_constants⟩ :=
    correspondence_coefficient_coordinates P A r σ fixed_parameter fixed_root
  have fixed_abscissa :=
    correspondence_coefficient_root P A r σ fixed_parameter fixed_root
  have fixed_ordinate := correspondence_coefficient_second_ordinate
    P A B r σ fixed_parameter fixed_ordinate_parameter fixed_root
  apply curve_function_hom_ext P
  · intro c
    simp only [RingHom.comp_apply, source_constants, constants, lifted_constants]
  · simp only [RingHom.comp_apply, source_abscissa, abscissa, fixed_abscissa]
  · simp only [RingHom.comp_apply, source_ordinate, ordinate, fixed_ordinate]

#print axioms correspondence_coefficient_coordinates
#print axioms correspondence_coefficient_second_ordinate
#print axioms correspondence_second_projection_equivariant

end
end BealCM.RealCorrespondence
