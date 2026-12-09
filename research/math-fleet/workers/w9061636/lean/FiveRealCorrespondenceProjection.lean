import FiveCurveGenericEvaluation

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The embedded coordinate functions satisfy their defining curve equation. -/
theorem embedded_curve_point (P : K[X]) (j : doubleCover P →+* F)
    (constants : ∀ c : K, algebraMap K F c = j (scalar P c)) :
    (j (ycoord P)) ^ 2 = aeval (j (xcoord P)) P := by
  have polynomial_map :
      j.comp (algebraMap K[X] (doubleCover P)) =
        (aeval (j (xcoord P)) : K[X] →ₐ[K] F).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simpa [scalar] using (constants c).symm
    · simp [xcoord]
  have coordinate_square :
      (ycoord P) ^ 2 = algebraMap K[X] (doubleCover P) P := by
    change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  calc
    (j (ycoord P)) ^ 2 = j ((ycoord P) ^ 2) := (map_pow j _ _).symm
    _ = j (algebraMap K[X] (doubleCover P) P) := congrArg j coordinate_square
    _ = aeval (j (xcoord P)) P := RingHom.congr_fun polynomial_map P

theorem embedded_frey_evaluation (P : K[X]) (j : doubleCover P →+* F)
    (constants : ∀ c : K, algebraMap K F c = j (scalar P c))
    (A B : K) (model : P = freyValue (C A) (C B) X) (t : F) :
    aeval t P = freyValue (j (scalar P A)) (j (scalar P B)) t := by
  calc
    aeval t P = aeval t (freyValue (C A) (C B) X) := congrArg (aeval t) model
    _ = freyValue (j (scalar P A)) (j (scalar P B)) t := by
      simp [freyValue, constants]

section CharacteristicZero
variable [CharZero K]

/-- The rational second ordinate satisfies the defining Frey equation
in the actual embedded function field. -/
theorem generic_second_projection_point
    (P : K[X]) (j : doubleCover P →+* F) (injective : Function.Injective j)
    (constants : ∀ c : K, algebraMap K F c = j (scalar P c))
    (A B r : K) (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (z : F)
    (relation : correspondence (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z = 0) :
    (secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z) ^ 2 = aeval z P := by
  have two : (2 : F) ≠ 0 := by
    intro zero
    have impossible : (2 : K) = 0 :=
      (algebraMap K F).injective (by simpa using zero)
    norm_num at impossible
  have root_image : (j (scalar P r)) ^ 2 = 5 := by
    simpa only [map_pow, map_ofNat, RingHom.comp_apply] using
      congrArg (j.comp (scalar P)) square_root
  have point :
      (j (ycoord P)) ^ 2 =
        freyValue (j (scalar P A)) (j (scalar P B)) (j (xcoord P)) :=
    (embedded_curve_point P j constants).trans
      (embedded_frey_evaluation P j constants A B model (j (xcoord P)))
  have abscissa_nonzero : j (xcoord P) ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply injective
    simpa only [map_zero] using zero
  have denominator_nonzero := generic_projection_denominator_nonzero
    P j injective A r square_root z relation
  exact (second_ordinate_on_curve
    (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
    (j (xcoord P)) (j (ycoord P)) z
    two root_image point relation abscissa_nonzero denominator_nonzero).trans
      (embedded_frey_evaluation P j constants A B model z).symm

/-- The second projection is an actual injective map from the Frey
function field, with its values on both coordinates and every constant. -/
theorem exists_generic_second_function_map
    [IsAlgClosed K] (P : K[X]) [IsDomain (doubleCover P)]
    (j : doubleCover P →+* F) (injective : Function.Injective j)
    (constants : ∀ c : K, algebraMap K F c = j (scalar P c))
    (A B r : K) (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (z : F)
    (relation : correspondence (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z = 0) :
    ∃ ψ : FractionRing (doubleCover P) →+* F,
      Function.Injective ψ ∧
      (∀ c : K, ψ (algebraMap (doubleCover P) (FractionRing (doubleCover P))
        (scalar P c)) = algebraMap K F c) ∧
      ψ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) = z ∧
      ψ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) =
        secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
          (j (xcoord P)) (j (ycoord P)) z := by
  let w := secondOrdinate (j (scalar P A)) (j (scalar P B)) (j (scalar P r))
    (j (xcoord P)) (j (ycoord P)) z
  have point : w ^ 2 = aeval z P :=
    generic_second_projection_point P j injective constants A B r model square_root z relation
  have transcendental : Transcendental K z :=
    generic_correspondence_root_transcendental P j injective constants A r square_root z relation
  let ψ := curveFunctionMap P z w point transcendental
  refine ⟨ψ, ψ.injective, ?_, ?_, ?_⟩
  · intro c
    simp [ψ]
  · simp [ψ]
  · simp [ψ, w]

end CharacteristicZero

#print axioms embedded_curve_point
#print axioms embedded_frey_evaluation
#print axioms generic_second_projection_point
#print axioms exists_generic_second_function_map

end
end BealCM.RealCorrespondence
