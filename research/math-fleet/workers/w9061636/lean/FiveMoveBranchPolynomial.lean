import FiveHorizontalSections
import FiveSlopeOneBranchMove
import Mathlib.Algebra.Polynomial.Monic

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open FormalPicard

/-- Intersecting the actual integral quintic with the fixed line through
a section leaves a monic quartic after removing that section. -/
theorem branch_line_quartic {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (u v : R) (relation : v ^ 2 = P.eval u) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = 4 ∧
      P - (X + C (v - u)) ^ 2 = (X - C u) * Q := by
  let D : R[X] := X + C (v - u)
  let N : R[X] := P - D ^ 2
  have lower : (D ^ 2).natDegree < P.natDegree := by
    rw [degree]
    dsimp [D]
    rw [natDegree_pow_X_add_C]
    decide
  have mono : N.Monic := monic.sub_of_left (degree_lt_degree lower)
  have deg : N.natDegree = 5 := (natDegree_sub_eq_left_of_natDegree_lt lower).trans degree
  have root : N.IsRoot u := by
    change N.eval u = 0
    simp only [N, D, eval_sub, eval_pow, eval_add, eval_X, eval_C]
    rw [show u + (v - u) = v by ring, relation, sub_self]
  obtain ⟨Q, factor⟩ := dvd_iff_isRoot.mpr root
  have mq : Q.Monic := (monic_X_sub_C u).of_mul_monic_left (factor ▸ mono)
  have dq : Q.natDegree = 4 := by
    rw [factor, (monic_X_sub_C u).natDegree_mul mq, natDegree_X_sub_C] at deg
    omega
  exact ⟨Q, mq, dq, factor⟩

/-- The residual quartic of this fixed line is the same translated
separable quartic at each branch section. -/
theorem branch_line_quartic_reduction {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (q : R →+* k) (P Q : R[X]) (u v : R) (relation : v ^ 2 = P.eval u)
    (model : P.map q = X ^ 5 - X) (ordinate : q v = 0)
    (factor : P - (X + C (v - u)) ^ 2 = (X - C u) * Q) :
    Q.map q = (X - C (q u)) ^ 4 - (X - C (q u)) - 1 := by
  have branch : (q u) ^ 5 - q u = 0 := by
    have equation := congrArg q relation
    rw [map_pow, ordinate, zero_pow (by decide : 2 ≠ 0),
      ← eval₂_at_apply, ← eval_map, model] at equation
    simpa using equation.symm
  have constant : (C (q u) : k[X]) ^ 5 - C (q u) = 0 := by
    rw [← map_pow, ← map_sub, branch, map_zero]
  have normal := SlopeOne.norm_at_branch (C (q u)) (X - C (q u)) constant
  rw [show C (q u) + (X - C (q u)) = (X : k[X]) by ring] at normal
  apply mul_left_cancel₀ (X_sub_C_ne_zero (q u))
  calc
    (X - C (q u)) * Q.map q = (P - (X + C (v - u)) ^ 2).map q := by
      rw [factor, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    _ = (X - C (q u)) * ((X - C (q u)) ^ 4 - (X - C (q u)) - 1) := by
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
        map_sub, ordinate, model, sub_eq_add_neg] using normal

/-- Each of the four replacement roots gives an integral point with
nonzero reduced ordinate. It consequently belongs to the common open
where the actual wild and tame coordinate maps are regular. -/
theorem branch_line_replacement {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (q : R →+* k) (P Q : R[X]) (u v : R) (ordinate : q v = 0)
    (factor : P - (X + C (v - u)) ^ 2 = (X - C u) * Q)
    (reduction : Q.map q = (X - C (q u)) ^ 4 - (X - C (q u)) - 1)
    (r : R) (root : Q.eval r = 0) :
    (v + r - u) ^ 2 = P.eval r ∧ q (r - u) ≠ 0 ∧ q (v + r - u) ≠ 0 := by
  have line := congrArg (Polynomial.eval r) factor
  simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C, eval_mul, root, mul_zero] at line
  have closed : (q r - q u) ^ 4 - (q r - q u) - 1 = 0 := by
    have equation := congrArg q root
    rw [← eval₂_at_apply, ← eval_map, reduction] at equation
    simpa using equation
  have nonzero := (SlopeOne.quartic_root_simple (q r - q u) closed).1
  refine ⟨?_, by simpa only [map_sub] using nonzero, ?_⟩
  · linear_combination -line
  · simpa only [map_sub, map_add, ordinate, zero_add] using nonzero

#print axioms branch_line_quartic
#print axioms branch_line_quartic_reduction
#print axioms branch_line_replacement
end
end BealCM.FiveFibre.GeometricOdd
