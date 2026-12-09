import FiveCorrespondenceIrreducible
import FiveRealCorrespondenceProjection
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The exact correspondence polynomial over the actual Frey function field. -/
def functionCorrespondencePolynomial (P : K[X]) [IsDomain (doubleCover P)]
    (A r : K) : (FractionRing (doubleCover P))[X] :=
  let j := algebraMap (doubleCover P) (FractionRing (doubleCover P))
  let s := j (xcoord P)
  let v := j (ycoord P)
  let a := j (scalar P A)
  let root := j (scalar P r)
  C (4 * s ^ 2) * X ^ 2 +
    C (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a) * X +
    C ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s)

theorem function_correspondence_irreducible
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0) :
    Irreducible (functionCorrespondencePolynomial P A r) :=
  frey_function_correspondence_irreducible P A B r model square_root parameter_nonzero

theorem function_correspondence_degree (P : K[X]) [IsDomain (doubleCover P)]
    (A r : K) :
    (functionCorrespondencePolynomial P A r).natDegree = 2 := by
  let F := FractionRing (doubleCover P)
  let j := algebraMap (doubleCover P) F
  have abscissa : j (xcoord P) ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply IsFractionRing.injective (doubleCover P) F
    simpa only [map_zero] using zero
  have four : (4 : F) ≠ 0 := by
    let constants := j.comp (scalar P)
    intro zero
    have impossible : (4 : K) = 0 := constants.injective (by simpa using zero)
    norm_num at impossible
  have leading : (4 : F) * j (xcoord P) ^ 2 ≠ 0 :=
    mul_ne_zero four (pow_ne_zero 2 abscissa)
  unfold functionCorrespondencePolynomial
  compute_degree <;> exact leading

private theorem function_correspondence_nonzero
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K) :
    functionCorrespondencePolynomial P A r ≠ 0 := by
  intro zero
  have degree := function_correspondence_degree P A r
  rw [zero, Polynomial.natDegree_zero] at degree
  norm_num at degree

theorem function_correspondence_finite
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K) :
    FiniteDimensional (FractionRing (doubleCover P))
      (AdjoinRoot (functionCorrespondencePolynomial P A r)) :=
  (AdjoinRoot.powerBasis (function_correspondence_nonzero P A r)).finite

theorem function_correspondence_finrank
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K) :
    Module.finrank (FractionRing (doubleCover P))
      (AdjoinRoot (functionCorrespondencePolynomial P A r)) = 2 := by
  calc
    _ = (functionCorrespondencePolynomial P A r).natDegree :=
      (AdjoinRoot.powerBasis (function_correspondence_nonzero P A r)).finrank
    _ = 2 := function_correspondence_degree P A r

/-- The irreducible generic component supplies one actual quadratic
field extension and both Frey function-field projections. -/
theorem frey_two_function_projections
    [IsAlgClosed K] (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0) :
    let F := FractionRing (doubleCover P)
    let q := functionCorrespondencePolynomial P A r
    letI : Fact (Irreducible q) :=
      ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
    let L := AdjoinRoot q
    let j := (algebraMap F L).comp (algebraMap (doubleCover P) F)
    FiniteDimensional F L ∧ Module.finrank F L = 2 ∧
    ∃ ψ : F →+* L,
      Function.Injective ψ ∧
      (∀ c : K, ψ (algebraMap (doubleCover P) F (scalar P c)) = algebraMap K L c) ∧
      ψ (algebraMap (doubleCover P) F (xcoord P)) = AdjoinRoot.root q ∧
      ψ (algebraMap (doubleCover P) F (ycoord P)) =
        secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
          (j (xcoord P)) (j (ycoord P)) (AdjoinRoot.root q) := by
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P A r
  have : Fact (Irreducible q) :=
    ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
  let L := AdjoinRoot q
  let j := (algebraMap F L).comp (algebraMap (doubleCover P) F)
  refine ⟨function_correspondence_finite P A r,
    function_correspondence_finrank P A r, ?_⟩
  have injective : Function.Injective j :=
    (algebraMap F L).injective.comp (IsFractionRing.injective (doubleCover P) F)
  have constants (c : K) : algebraMap K L c = j (scalar P c) := by
    change algebraMap K L c =
      algebraMap F L (algebraMap (doubleCover P) F (scalar P c))
    rw [IsScalarTower.algebraMap_apply K F L,
      IsScalarTower.algebraMap_apply K (doubleCover P) F]
    rfl
  have root_equation : aeval (AdjoinRoot.root q) q = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have relation :
      correspondence (j (scalar P A)) (j (scalar P r))
        (j (xcoord P)) (j (ycoord P)) (AdjoinRoot.root q) = 0 := by
    simpa [q, functionCorrespondencePolynomial, correspondence, j] using root_equation
  exact exists_generic_second_function_map P j injective constants
    A B r model square_root (AdjoinRoot.root q) relation

#print axioms function_correspondence_irreducible
#print axioms function_correspondence_degree
#print axioms function_correspondence_finite
#print axioms function_correspondence_finrank
#print axioms frey_two_function_projections

end
end BealCM.RealCorrespondence
