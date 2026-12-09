import FiveOddCurveLocalization
import Mathlib.Data.ZMod.Basic

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open LocalizedTorsion

/-- A split quintic reducing to X^5-X has five distinct reduced
branch labels. The derivative excludes every repeated factor. -/
theorem split_quintic_reduced_distinct
    {R κ : Type*} [CommRing R] [Field κ] [CharP κ 5]
    (red : R →+* κ) (E : Fin 5 → R)
    (closed : (∏ i : Fin 5, X - C (E i)).map red = X ^ 5 - X) :
    Function.Injective (fun i => red (E i)) := by
  classical
  intro i j same
  by_contra different
  let P : κ[X] := ∏ t : Fin 5, X - C (red (E t))
  let B : κ[X] := ∏ t ∈ Finset.univ.erase i, X - C (red (E t))
  have reduced : P = X ^ 5 - X := by
    simpa only [P, map_prod, Polynomial.map_sub, map_X, map_C] using closed
  have factor : P = (X - C (red (E i))) * B :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have zero : B.eval (red (E i)) = 0 := by
    simp only [B, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_eq_zero_iff.mpr
    exact ⟨j, Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ j⟩,
      sub_eq_zero.mpr same⟩
  have derivative_zero : P.derivative.eval (red (E i)) = 0 := by
    rw [factor]
    simp [derivative_mul, zero]
  have five : (5 : κ) = 0 := CharP.cast_eq_zero κ 5
  have power : (X ^ 5 : κ[X]).derivative = 0 := by
    rw [derivative_X_pow]
    norm_num only [Nat.cast_ofNat]
    rw [five, C_0, zero_mul]
  have derivative : (X ^ 5 - X : κ[X]).derivative = -1 := by
    rw [derivative_sub, power, derivative_X, zero_sub]
  rw [reduced, derivative] at derivative_zero
  simpa using derivative_zero

/-- The same branch sections stay simple after every injective
coefficient embedding, giving the exact two-part smoothness condition. -/
theorem split_quintic_smooth_after_reduction
    {R κ K : Type*} [CommRing R] [Field κ] [CharP κ 5] [Field K]
    (red : R →+* κ) (f : R →+* K) (injective : Function.Injective f)
    (E : Fin 5 → R)
    (closed : (∏ i : Fin 5, X - C (E i)).map red = X ^ 5 - X)
    (two : (2 : K) ≠ 0) :
    ∀ u v : K, v ^ 2 = ((∏ i : Fin 5, X - C (E i)).map f).eval u →
      ((∏ i : Fin 5, X - C (E i)).map f).derivative.eval u ≠ 0 ∨ 2 * v ≠ 0 := by
  have distinct : Function.Injective (fun i => f (E i)) := by
    intro i j same
    apply split_quintic_reduced_distinct red E closed
    exact congrArg red (injective same)
  intro u v point
  by_cases zero : v = 0
  · left
    have root : (∏ i : Fin 5, X - C (f (E i))).eval u = 0 := by
      simpa only [map_prod, Polynomial.map_sub, map_X, map_C, zero, zero_pow (by decide)]
        using point.symm
    simpa only [map_prod, Polynomial.map_sub, map_X, map_C] using
      split_quintic_simple (fun i => f (E i)) distinct u root
  · exact Or.inr (mul_ne_zero two zero)

#print axioms split_quintic_reduced_distinct
#print axioms split_quintic_smooth_after_reduction

end
end BealCM.FiveFibre.GeometricOdd
