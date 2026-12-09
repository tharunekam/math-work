import FiveGenericOddPoints
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- A subfield containing the coefficients and both coordinate images
contains the image of the whole quadratic function field. -/
theorem curve_function_image_mem
    {K M L : Type*} [Field K] [Field M] [Field L] [Algebra M L]
    (P : K[X]) [IsDomain (doubleCover P)]
    (φ : FractionRing (doubleCover P) →+* L) (T : IntermediateField M L)
    (coefficients : ∀ c : K,
      φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P c)) ∈ T)
    (abscissa :
      φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) ∈ T)
    (ordinate :
      φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) ∈ T) :
    ∀ x : FractionRing (doubleCover P), φ x ∈ T := by
  let F := FractionRing (doubleCover P)
  let j := algebraMap (doubleCover P) F
  let h := φ.comp j
  have polynomial (Q : K[X]) :
      h (algebraMap K[X] (doubleCover P) Q) ∈ T := by
    refine Polynomial.induction_on' Q ?_ ?_
    · intro U V hU hV
      simpa only [_root_.map_add] using T.add_mem hU hV
    · intro n c
      have monomial :
          algebraMap K[X] (doubleCover P) (Polynomial.monomial n c) =
            scalar P c * xcoord P ^ n := by
        rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow]
        rfl
      rw [monomial, _root_.map_mul, _root_.map_pow]
      exact T.mul_mem (coefficients c) (_root_.pow_mem abscissa n)
  have coordinate (a : doubleCover P) : h a ∈ T := by
    have decomposition : a =
        algebraMap K[X] (doubleCover P) a.re +
          algebraMap K[X] (doubleCover P) a.im * ycoord P := by
      apply QuadraticAlgebra.ext <;>
        simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [decomposition, _root_.map_add, _root_.map_mul]
    exact T.add_mem (polynomial a.re) (T.mul_mem (polynomial a.im) ordinate)
  intro x
  obtain ⟨u, v, _, representation⟩ := IsFractionRing.div_surjective (doubleCover P) x
  rw [← representation, _root_.map_div₀]
  exact T.div_mem (coordinate u) (coordinate v)

/-- The coefficient field and the adjoined root generate every element
of the actual quotient field. -/
theorem adjoinRoot_field_eq_top
    {R M : Type*} [Field R] [Field M]
    (q : R[X]) [Fact (Irreducible q)] [Algebra M (AdjoinRoot q)]
    (T : IntermediateField M (AdjoinRoot q))
    (coefficients : ∀ c : R, AdjoinRoot.of q c ∈ T)
    (root : AdjoinRoot.root q ∈ T) : T = ⊤ := by
  have polynomial (p : R[X]) : AdjoinRoot.mk q p ∈ T := by
    refine Polynomial.induction_on' p ?_ ?_
    · intro U V hU hV
      simpa only [_root_.map_add] using T.add_mem hU hV
    · intro n c
      rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow]
      exact T.mul_mem (coefficients c) (_root_.pow_mem root n)
  apply top_unique
  intro x _
  exact AdjoinRoot.induction_on q x polynomial

#print axioms curve_function_image_mem
#print axioms adjoinRoot_field_eq_top

end
end BealCM.RealCorrespondence
