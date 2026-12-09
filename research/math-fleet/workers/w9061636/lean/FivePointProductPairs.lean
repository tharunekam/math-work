import FiveDoubleCoverBaseChange

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

theorem point_ideal_nonzero {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) (u v : R) : pointIdeal P u v ≠ ⊥ := by
  intro zero
  have member : xcoord P - scalar P u ∈ pointIdeal P u v :=
    Submodule.mem_sup_right (Ideal.subset_span rfl)
  rw [zero] at member
  have equal : xcoord P - scalar P u = 0 := by simpa using member
  have polynomial := congrArg QuadraticAlgebra.re equal
  exact X_sub_C_ne_zero u (by simpa [xcoord, scalar] using polynomial)

/-- A horizontal point product and its explicit opposite-ordinate
product have the actual monic abscissa projection as their product. -/
theorem point_product_opposite_pair {R k ι : Type*}
    [CommRing R] [Field k] [CharP k 5] [Fintype ι]
    (q : R →+* k) [IsLocalHom q] (P : R[X]) (model : P.map q = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j)) :
    (∏ j, pointIdeal P (u j) (v j)) *
      (∏ j, pointIdeal P (u j) (-v j)) =
        Ideal.span {algebraMap R[X] (doubleCover P) (∏ j : ι, X - C (u j))} := by
  have conjugate :
      (∏ j, pointIdeal P (u j) (v j)).map (starRingEnd (doubleCover P)) =
        ∏ j, pointIdeal P (u j) (-v j) := by
    change (Ideal.mapHom (starRingEnd (doubleCover P)))
      (∏ j, pointIdeal P (u j) (v j)) = _
    rw [map_prod]
    simp_rw [point_ideal_conjugate]
  simpa only [conjugate] using point_product_conjugate_pair q P model u v points

/-- The same actual monic point-product relation survives every specified
coefficient base change. -/
theorem point_product_opposite_pair_basechange {R S k ι : Type*}
    [CommRing R] [CommRing S] [Field k] [CharP k 5] [Fintype ι]
    (q : R →+* k) [IsLocalHom q] (f : R →+* S)
    (P : R[X]) (model : P.map q = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j)) :
    (∏ j, pointIdeal (P.map f) (f (u j)) (f (v j))) *
      (∏ j, pointIdeal (P.map f) (f (u j)) (f (-v j))) =
        Ideal.span {algebraMap S[X] (doubleCover (P.map f))
          (∏ j : ι, X - C (f (u j)))} := by
  let changeCoefficients := doubleCoverMap f P (P.map f) rfl
  have map_points (a b : ι → R) :
      (∏ j, pointIdeal P (a j) (b j)).map changeCoefficients =
        ∏ j, pointIdeal (P.map f) (f (a j)) (f (b j)) := by
    change (Ideal.mapHom changeCoefficients) (∏ j, pointIdeal P (a j) (b j)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ => point_ideal_basechange f P (P.map f) rfl _ _)
  have polynomial (H : R[X]) :
      changeCoefficients (algebraMap R[X] (doubleCover P) H) =
        algebraMap S[X] (doubleCover (P.map f)) (H.map f) := by
    apply QuadraticAlgebra.ext <;> simp [changeCoefficients, doubleCoverMap]
  have mapped := congrArg (Ideal.map changeCoefficients)
    (point_product_opposite_pair q P model u v points)
  simpa only [Ideal.map_mul, map_points, Ideal.map_span, Set.image_singleton,
    polynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] using mapped

#print axioms point_ideal_nonzero
#print axioms point_product_opposite_pair
#print axioms point_product_opposite_pair_basechange

end
end BealCM.FiveFibre.GeometricOdd
