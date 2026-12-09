import FiveRealCorrespondenceGeneric
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd

section AlgebraicallyClosedConstants
variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- Algebraic elements over the algebraically closed constant field
are images of constants. -/
theorem algebraic_element_is_constant (z : F) (algebraic : IsAlgebraic K z) :
    ∃ c : K, algebraMap K F c = z := by
  let L : IntermediateField K F := IntermediateField.adjoin K {z}
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional algebraic.isIntegral
  obtain ⟨c, constant⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
      ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  exact ⟨c, congrArg (algebraMap L F) constant⟩

end AlgebraicallyClosedConstants

section GenericProjection
variable {K F : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [Field F] [Algebra K F]

/-- The second abscissa of the actual generic correspondence is
transcendental over the algebraically closed constant field. -/
theorem generic_correspondence_root_transcendental
    (P : K[X]) (j : doubleCover P →+* F) (injective : Function.Injective j)
    (constants : ∀ c : K, algebraMap K F c = j (scalar P c))
    (A r : K) (square_root : r ^ 2 = 5) (z : F)
    (relation : correspondence (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z = 0) :
    Transcendental K z := by
  intro algebraic
  obtain ⟨c, constant⟩ := algebraic_element_is_constant z algebraic
  rw [constants] at constant
  apply generic_correspondence_no_constant_root P A r c square_root
  apply injective
  simpa only [correspondence, _root_.map_add, _root_.map_sub, _root_.map_neg,
    _root_.map_mul, _root_.map_pow, _root_.map_ofNat, _root_.map_one,
    _root_.map_zero, constant] using relation

end GenericProjection

#print axioms algebraic_element_is_constant
#print axioms generic_correspondence_root_transcendental

end BealCM.RealCorrespondence
