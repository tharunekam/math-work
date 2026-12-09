import FivePointProductClasses
import FivePointProductBaseChange
import FiveCharacteristicFiveBranches
import FiveClassMapFunctor

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- The actual map from a specified reduced quintic model into the
concrete closed common-open subring. -/
def closedModelMap {k : Type*} [Field k] (P : k[X])
    (model : P = X ^ 5 - X) : doubleCover P →+* closedOpen k :=
  (closedCurveMap k).comp (doubleCoverMap (RingHom.id k) P (branchPolynomial (0 : k))
    (by simpa only [Polynomial.map_id, branchPolynomial, map_zero, add_zero] using model))

theorem closed_model_map_injective {k : Type*} [Field k]
    (P : k[X]) (model : P = X ^ 5 - X) :
    Function.Injective (closedModelMap P model) :=
  (closed_curve_map_injective k).comp
    (double_cover_map_injective (RingHom.id k) Function.injective_id P
      (branchPolynomial (0 : k)) _)

theorem closed_model_point_product {k ι : Type*} [Field k] [Fintype ι]
    (P : k[X]) (model : P = X ^ 5 - X) (u v : ι → k) :
    (∏ j, pointIdeal P (u j) (v j)).map (closedModelMap P model) =
      (∏ j, pointIdeal (branchPolynomial (0 : k)) (u j) (v j)).map (closedCurveMap k) := by
  rw [closedModelMap, ← Ideal.map_map, point_product_basechange]

theorem closed_model_dedekind {k : Type*} [Field k] [CharP k 5]
    (P : k[X]) (model : P = X ^ 5 - X) :
    IsDedekindDomain (doubleCover P) := by
  rw [model]
  exact characteristic_five_curve_dedekind k

theorem closed_open_dedekind_of_char_five (k : Type*) [Field k] [CharP k 5] :
    IsDedekindDomain (closedOpen k) := by
  have : IsDedekindDomain (CurveRing (0 : k)) := by
    simpa only [CurveRing, branchPolynomial, map_zero, add_zero] using
      characteristic_five_curve_dedekind k
  apply IsLocalization.isDedekindDomain (CurveRing (0 : k))
    (M := Submonoid.powers (fibreY (0 : k))) ?_ (closedOpen k)
  rintro z ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    (pow_ne_zero n (ordinate_nonzero (branchPolynomial (0 : k))))

/-- Vanishing of the actual extended point class is exactly the
principality of the corresponding concrete closed-open point product. -/
theorem closed_model_point_class_one_iff {k ι : Type*}
    [Field k] [CharP k 5] [Fintype ι]
    (P : k[X]) (model : P = X ^ 5 - X)
    [IsDedekindDomain (doubleCover P)] (u v : ι → k) :
    classMap (closedModelMap P model) (closed_model_map_injective P model)
        (pointProductClass P u v) = 1 ↔
      ((∏ j, pointIdeal (branchPolynomial (0 : k)) (u j) (v j)).map
        (closedCurveMap k)).IsPrincipal := by
  have : IsDedekindDomain (closedOpen k) := closed_open_dedekind_of_char_five k
  unfold pointProductClass
  rw [classMap_integral, ClassGroup.mk0_eq_one_iff, closed_model_point_product]

#print axioms closedModelMap
#print axioms closed_model_map_injective
#print axioms closed_model_point_product
#print axioms closed_model_dedekind
#print axioms closed_open_dedekind_of_char_five
#print axioms closed_model_point_class_one_iff

end
end BealCM.FiveFibre.GeometricOdd
