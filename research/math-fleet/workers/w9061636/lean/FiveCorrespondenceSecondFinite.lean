import FiveRealCorrespondenceField
import FiveCorrespondenceReversePolynomial
import FiveFunctionFieldGenerators
import Mathlib.Algebra.Ring.CharZero
import Mathlib.RingTheory.Algebraic.Integral

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The actual second projection makes the correspondence field a
finite extension. The proof uses the reverse abscissa relation and
the explicit generators of both function fields. -/
theorem frey_second_projection_finite
    {K : Type*} [Field K] [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0) :
    let F := FractionRing (doubleCover P)
    let q := functionCorrespondencePolynomial P A r
    letI : Fact (Irreducible q) :=
      ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
    let L := AdjoinRoot q
    ∀ ψ : F →+* L,
      (∀ c : K,
        ψ (algebraMap (doubleCover P) F (scalar P c)) =
          AdjoinRoot.of q (algebraMap (doubleCover P) F (scalar P c))) →
      ψ (algebraMap (doubleCover P) F (xcoord P)) = AdjoinRoot.root q →
      letI : Algebra F L := ψ.toAlgebra
      FiniteDimensional F L := by
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P A r
  have : Fact (Irreducible q) :=
    ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
  let L := AdjoinRoot q
  intro ψ coefficients root_image
  let : Algebra F L := ψ.toAlgebra
  let j0 := algebraMap (doubleCover P) F
  let c := j0.comp (scalar P)
  let j := (AdjoinRoot.of q).comp j0
  let s := j (xcoord P)
  let v := j (ycoord P)
  have : CharZero F := (RingHom.charZero_iff c.injective).mp inferInstance
  have constants (a : K) : algebraMap F L (c a) = j (scalar P a) :=
    coefficients a
  have injective : Function.Injective j :=
    (AdjoinRoot.of q).injective.comp (IsFractionRing.injective (doubleCover P) F)
  have original_abscissa_nonzero : s ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply injective
    simpa only [map_zero] using zero
  have second_abscissa_nonzero : j0 (xcoord P) ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply IsFractionRing.injective (doubleCover P) F
    simpa only [map_zero] using zero
  have root_parameter : (c r) ^ 2 = 5 := by
    simpa only [map_pow, map_ofNat] using congrArg c square_root
  have coordinate_point :
      (ycoord P) ^ 2 = freyValue (scalar P A) (scalar P B) (xcoord P) := by
    calc
      (ycoord P) ^ 2 = algebraMap K[X] (doubleCover P) P := by
        change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
        rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
        rfl
      _ = _ := by
        rw [model]
        simp [freyValue, scalar, xcoord, map_ofNat]
  have original_point :
      v ^ 2 = freyValue (j (scalar P A)) (j (scalar P B)) s := by
    simpa only [freyValue, map_add, map_mul, map_pow, map_ofNat] using
      congrArg j coordinate_point
  have point :
      v ^ 2 = freyValue (algebraMap F L (c A)) (algebraMap F L (c B)) s := by
    rw [constants A, constants B]
    exact original_point
  have original_relation :
      correspondence (j (scalar P A)) (j (scalar P r))
        s v (AdjoinRoot.root q) = 0 := by
    have equation := AdjoinRoot.eval₂_root q
    simpa [q, functionCorrespondencePolynomial, correspondence, j, s, v,
      map_ofNat] using equation
  have root_value : algebraMap F L (j0 (xcoord P)) = AdjoinRoot.root q :=
    root_image
  have relation :
      correspondence (algebraMap F L (c A)) (algebraMap F L (c r))
        s v (algebraMap F L (j0 (xcoord P))) = 0 := by
    rw [constants A, constants r, root_value]
    exact original_relation
  have abscissa_integral : IsIntegral F s :=
    (correspondence_first_abscissa_isAlgebraic (c A) (c B) (c r) (j0 (xcoord P))
      s v root_parameter second_abscissa_nonzero point relation
      original_abscissa_nonzero).isIntegral
  have ordinate_integral : IsIntegral F v := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [point]
    have integral_sum : IsIntegral F
        (s ^ 6 + algebraMap F L (10 * c A) * s ^ 3 +
          algebraMap F L (12 * c B) * s + algebraMap F L (5 * c A ^ 2)) :=
      (((abscissa_integral.pow 6).add
        (isIntegral_algebraMap.mul (abscissa_integral.pow 3))).add
          (isIntegral_algebraMap.mul abscissa_integral)).add isIntegral_algebraMap
    simpa only [freyValue, map_mul, map_pow, map_ofNat] using integral_sum
  let T : IntermediateField F L := IntermediateField.adjoin F {s, v}
  have finite : FiniteDimensional F T :=
    IntermediateField.finiteDimensional_adjoin_pair abscissa_integral ordinate_integral
  have first_coefficients (a : F) : AdjoinRoot.of q a ∈ T :=
    curve_function_image_mem P (AdjoinRoot.of q) T
      (fun b => by
        rw [← coefficients b]
        exact T.algebraMap_mem (c b))
      (IntermediateField.mem_adjoin_pair_left F s v)
      (IntermediateField.mem_adjoin_pair_right F s v) a
  have root_mem : AdjoinRoot.root q ∈ T := by
    rw [← root_value]
    exact T.algebraMap_mem (j0 (xcoord P))
  have all : T = ⊤ := adjoinRoot_field_eq_top q T first_coefficients root_mem
  have : FiniteDimensional F (⊤ : IntermediateField F L) := by
    simpa only [all] using finite
  exact (IntermediateField.topEquiv :
    (⊤ : IntermediateField F L) ≃ₐ[F] L).toLinearEquiv.finiteDimensional

/-- Both projections of the constructed irreducible correspondence
are finite function-field extensions. -/
theorem frey_two_finite_function_projections
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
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
          (j (xcoord P)) (j (ycoord P)) (AdjoinRoot.root q) ∧
      (letI : Algebra F L := ψ.toAlgebra; FiniteDimensional F L) := by
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P A r
  have : Fact (Irreducible q) :=
    ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
  let L := AdjoinRoot q
  obtain ⟨finite, rank, ψ, injective, coefficients, abscissa, ordinate⟩ :=
    frey_two_function_projections P A B r model square_root parameter_nonzero
  refine ⟨finite, rank, ψ, injective, coefficients, abscissa, ordinate, ?_⟩
  apply frey_second_projection_finite P A B r model square_root parameter_nonzero ψ
  · intro c
    calc
      ψ (algebraMap (doubleCover P) F (scalar P c)) = algebraMap K L c :=
        coefficients c
      _ = AdjoinRoot.of q (algebraMap (doubleCover P) F (scalar P c)) := by
        rw [IsScalarTower.algebraMap_apply K F L,
          IsScalarTower.algebraMap_apply K (doubleCover P) F]
        rfl
  · exact abscissa

#print axioms frey_second_projection_finite
#print axioms frey_two_finite_function_projections

end
end BealCM.RealCorrespondence
