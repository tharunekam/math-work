import FiveMoveBranchPolynomial
import FiveSplitRootEnumeration
import FiveGraphDivisorProduct

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- The translated residual quartic has an explicit polynomial Bezout
identity, so its separability needs no algebraic-closure assumption. -/
theorem translated_branch_quartic_separable {k : Type*} [Field k] [CharP k 5] (u : k) :
    ((X - C u) ^ 4 - (X - C u) - 1).Separable := by
  let t : k[X] := X - C u
  have derivative : (t ^ 4 - t - 1).derivative = 4 * t ^ 3 - 1 := by
    simp [t, derivative_pow]
  refine ⟨2 * t ^ 2 - t - 2, 2 * t ^ 3 - t ^ 2 - 2 * t + 1, ?_⟩
  rw [derivative]
  exact SlopeOne.quartic_bezout t

/-- After the finite integral splitting extension, a branch-reducing
point is equivalent to the negative of four actual integral points
whose ordinates are units. The displayed relation is principal in the
genuine generic double-cover coordinate ring. -/
theorem move_branch_point_given_split {R k K : Type*}
    [CommRing R] [IsDomain R] [Field k] [CharP k 5] [Field K]
    (q : R →+* k) [IsLocalHom q] (f : R →+* K) (f_injective : Function.Injective f)
    (P Q : R[X]) (u v : R) (relation : v ^ 2 = P.eval u)
    (model : P.map q = X ^ 5 - X) (ordinate : q v = 0)
    (monic : Q.Monic) (degree : Q.natDegree = 4) (split : Q.Splits)
    (factor : P - (X + C (v - u)) ^ 2 = (X - C u) * Q) :
    ∃ (r : Fin 4 → R) (z : doubleCover (P.map f)),
      (∀ j, (v + r j - u) ^ 2 = P.eval (r j)) ∧
      (∀ j, IsUnit (v + r j - u)) ∧ Function.Injective (fun j => q (r j)) ∧
      z ≠ 0 ∧
      pointIdeal (P.map f) (f u) (f v) *
        (∏ j : Fin 4, pointIdeal (P.map f) (f (r j)) (f (v + r j - u))) =
          Ideal.span {z} := by
  classical
  have reduction := branch_line_quartic_reduction q P Q u v relation model ordinate factor
  obtain ⟨r, product, roots⟩ := monic_split_root_list Q monic 4 degree split
  have separable : (Q.map q).Separable := by
    rw [reduction]
    exact translated_branch_quartic_separable (q u)
  have residual_injective := split_root_reductions_injective q Q r product separable
  have replacement (j : Fin 4) :=
    branch_line_replacement q P Q u v ordinate factor reduction (r j) (roots j)
  have integral_injective : Function.Injective r := by
    intro i j equal
    apply residual_injective
    rw [equal]
  let a : Option (Fin 4) → R := fun j => j.elim u r
  have a_injective : Function.Injective a := by
    rintro (_ | i) (_ | j) equal
    · rfl
    · change u = r j at equal
      exact False.elim ((replacement j).2.1 (by rw [← equal, sub_self, map_zero]))
    · change r i = u at equal
      exact False.elim ((replacement i).2.1 (by rw [equal, sub_self, map_zero]))
    · exact congrArg some (integral_injective equal)
  let D : R[X] := X + C (v - u)
  let Pg := P.map f
  let Dg := D.map f
  let z : doubleCover Pg := ycoord Pg - algebraMap K[X] (doubleCover Pg) Dg
  have generic_factor : Pg - Dg ^ 2 =
      C (1 : K) * (∏ j : Option (Fin 4), X - C (f (a j))) := by
    change P.map f - (D.map f) ^ 2 = _
    rw [← Polynomial.map_pow, ← Polynomial.map_sub]
    change (P - (X + C (v - u)) ^ 2).map f = _
    rw [factor, product, Polynomial.map_mul, Polynomial.map_prod]
    simp [a, Polynomial.map_sub, Fintype.prod_option]
  have graph := graph_principal_product Pg Dg 1 one_ne_zero
    (fun j : Option (Fin 4) => f (a j)) (f_injective.comp a_injective) generic_factor
  have line_value (b : R) : Dg.eval (f b) = f (v + b - u) := by
    simp [Dg, D, map_sub, map_add]
    ring
  have z_nonzero : z ≠ 0 := by
    intro zero
    have imaginary := congrArg QuadraticAlgebra.im zero
    simpa [z, ycoord] using imaginary
  refine ⟨r, z, fun j => (replacement j).1, ?_, residual_injective, z_nonzero, ?_⟩
  · intro j
    exact (isUnit_map_iff q _).mp (isUnit_iff_ne_zero.mpr (replacement j).2.2)
  · simpa only [Fintype.prod_option, a, Option.elim_none, Option.elim_some,
      line_value, add_sub_cancel_right] using graph

#print axioms translated_branch_quartic_separable
#print axioms move_branch_point_given_split
end
end BealCM.FiveFibre.GeometricOdd
