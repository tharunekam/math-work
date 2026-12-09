import FiveBoundarySecondProjection
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open BealCM.RealCorrespondence
noncomputable section

/-- The two integral second coordinates give a genuine residue point
over the exceptional first branch. -/
theorem boundary_second_residue_point
    {k L : Type*} [Field k] [CharZero k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (A B r s a b : k) (nonzeroS : s ≠ 0) (nonzeroB : b ≠ 0)
    (U V z w Xtarget : L) (e : ℤ) (positive : 0 < e)
    (firstX : nu (U - c s) = ((2 * e : ℤ) : WithTop ℤ))
    (firstY : nu V = (e : WithTop ℤ))
    (relation : correspondence (c A) (c r) U V z = 0)
    (secondPoint : w ^ 2 = freyValue (c A) (c B) z)
    (targetFinite : z - c s ≠ 0)
    (targetCoordinate : Xtarget = c a + c b / (z - c s))
    (targetRegular : 0 ≤ nu Xtarget) :
    let O := boundaryValuationRing nu
    let residue := IsLocalRing.residue O
    let constants := residue.comp (boundaryCoefficientMap nu c coefficients)
    ∃ z0 w0 : O,
      (z0 : L) = z ∧ (w0 : L) = w ∧
      residue z0 - constants s ≠ 0 ∧
      correspondence (constants A) (constants r) (constants s) 0 (residue z0) = 0 ∧
      (residue w0) ^ 2 = freyValue (constants A) (constants B) (residue z0) := by
  let O := boundaryValuationRing nu
  let residue := IsLocalRing.residue O
  let C := boundaryCoefficientMap nu c coefficients
  obtain ⟨u, v, imageU, imageV, reduceU, reduceV⟩ :=
    boundary_original_residues nu c coefficients U V s e positive firstX firstY
  have positiveU : 0 < nu (U - c s) := by
    rw [firstX]
    exact_mod_cast (show 0 < 2 * e by omega)
  have regularV : 0 ≤ nu V := by
    rw [firstY]
    exact_mod_cast positive.le
  obtain ⟨regularZ, regularW⟩ :=
    boundary_second_coordinates_integral nu c coefficients A B r s nonzeroS
      U V z w positiveU regularV relation secondPoint
  let z0 : O := ⟨z, regularZ⟩
  let w0 : O := ⟨w, regularW⟩
  have integralRelation : correspondence (C A) (C r) u v z0 = 0 := by
    apply Subtype.val_injective
    change correspondence (c A) (c r) (u : L) (v : L) z = 0
    rw [imageU, imageV]
    exact relation
  have integralPoint : w0 ^ 2 = freyValue (C A) (C B) z0 := by
    apply Subtype.val_injective
    exact secondPoint
  have reducedRelation :
      correspondence (residue (C A)) (residue (C r)) (residue u)
        (residue v) (residue z0) = 0 := by
    have naturality :
        residue (correspondence (C A) (C r) u v z0) =
          correspondence (residue (C A)) (residue (C r)) (residue u)
            (residue v) (residue z0) := by
      simp [correspondence, map_ofNat]
    rw [← naturality, integralRelation, map_zero]
  have reducedPoint :
      (residue w0) ^ 2 = freyValue (residue (C A)) (residue (C B)) (residue z0) := by
    simpa [freyValue, map_ofNat] using congrArg residue integralPoint
  have separation : nu (z - c s) = 0 :=
    boundary_target_separation nu c coefficients Xtarget z s a b nonzeroB
      targetFinite targetCoordinate targetRegular regularZ
  have separated : residue z0 - residue (C s) ≠ 0 := by
    intro zero
    have positiveDifference :=
      (boundary_residue_zero_iff nu (z0 - C s)).mp
        (by simpa only [map_sub] using zero)
    change 0 < nu (z - c s) at positiveDifference
    rw [separation] at positiveDifference
    exact lt_irrefl _ positiveDifference
  refine ⟨z0, w0, rfl, rfl, separated, ?_, reducedPoint⟩
  simpa only [reduceU, reduceV] using reducedRelation

/-- An integral element over algebraically closed constants is a
constant, with no algebraicity assumption on the ambient field. -/
theorem integral_element_is_scalar
    {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (x : K) (integral : IsIntegral k x) :
    ∃ a : k, algebraMap k K a = x := by
  let p := minpoly k x
  have leading : p.leadingCoeff = 1 := minpoly.monic integral
  have degree : p.degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible integral)
  have equation : aeval x p = 0 := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one degree, leading, C_1, one_mul,
    aeval_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at equation
  refine ⟨-p.coeff 0, ?_⟩
  rw [map_neg]
  exact equation.symm

/-- The exceptional fibre equations place both residue coordinates
in the original algebraically closed geometric field. -/
theorem exceptional_residue_coordinates_are_scalars
    {k K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K]
    (c : k →+* K) (A B r s : k) (nonzeroS : s ≠ 0) (z w : K)
    (relation : correspondence (c A) (c r) (c s) 0 z = 0)
    (point : w ^ 2 = freyValue (c A) (c B) z) :
    ∃ z0 w0 : k, c z0 = z ∧ c w0 = w ∧
      correspondence A r s 0 z0 = 0 ∧ w0 ^ 2 = freyValue A B z0 := by
  let : Algebra k K := c.toAlgebra
  let linear := (r - 3) * s ^ 3 + (r + 5) * A
  let constant := (r - 1) * s ^ 4 + (3 * r + 5) * A * s
  let p : k[X] := C (4 * s ^ 2) * X ^ 2 + C linear * X + C constant
  have nonzero : p ≠ 0 := by
    intro zero
    have coefficient := congrArg (fun q : k[X] => q.coeff 2) zero
    have bad : 4 * s ^ 2 = 0 := by simpa [p] using coefficient
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 nonzeroS)) bad
  have root : aeval z p = 0 := by
    change Polynomial.eval₂ c z p = 0
    simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_pow]
    dsimp only [linear, constant]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    dsimp only [correspondence] at relation
    linear_combination relation
  have algebraicZ : IsAlgebraic k z := ⟨p, nonzero, root⟩
  obtain ⟨z0, imageZ⟩ := integral_element_is_scalar z algebraicZ.isIntegral
  have value : w ^ 2 = c (freyValue A B z0) := by
    rw [← imageZ] at point
    simpa [freyValue, map_ofNat] using point
  have algebraicW : IsAlgebraic k w := by
    refine ⟨X ^ 2 - C (freyValue A B z0), ?_, ?_⟩
    · intro zero
      have coefficient := congrArg (fun q : k[X] => q.coeff 2) zero
      simpa using coefficient
    · change Polynomial.eval₂ c w (X ^ 2 - C (freyValue A B z0)) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, value, sub_self]
  obtain ⟨w0, imageW⟩ := integral_element_is_scalar w algebraicW.isIntegral
  refine ⟨z0, w0, imageZ, imageW, ?_, ?_⟩
  · apply c.injective
    simpa [correspondence, map_ofNat, imageZ] using relation
  · apply c.injective
    simpa [freyValue, map_ofNat, imageZ, imageW] using point

#print axioms boundary_second_residue_point
#print axioms integral_element_is_scalar
#print axioms exceptional_residue_coordinates_are_scalars

end
end BealCM.FiveFibre.ProjectiveCorrespondence
