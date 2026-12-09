import FivePointProductPairs
import Mathlib.RingTheory.ClassGroup.Basic

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- The actual ideal class of a finite positive point product. -/
def pointProductClass {k ι : Type*} [Field k] [Fintype ι]
    (P : k[X]) [IsDedekindDomain (doubleCover P)] (u v : ι → k) :
    ClassGroup (doubleCover P) :=
  ClassGroup.mk0 ⟨∏ j, pointIdeal P (u j) (v j),
    mem_nonZeroDivisors_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero P _ _))⟩

theorem point_product_class_one_iff {k ι : Type*} [Field k] [Fintype ι]
    (P : k[X]) [IsDedekindDomain (doubleCover P)] (u v : ι → k) :
    pointProductClass P u v = 1 ↔ (∏ j, pointIdeal P (u j) (v j)).IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

theorem point_product_class_power_iff {k ι : Type*} [Field k] [Fintype ι]
    (P : k[X]) [IsDedekindDomain (doubleCover P)] (u v : ι → k) (m : ℕ) :
    (pointProductClass P u v) ^ m = 1 ↔
      ((∏ j, pointIdeal P (u j) (v j)) ^ m).IsPrincipal := by
  let I : (Ideal (doubleCover P))⁰ :=
    ⟨∏ j, pointIdeal P (u j) (v j),
      mem_nonZeroDivisors_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero P _ _))⟩
  change (ClassGroup.mk0 I) ^ m = 1 ↔ _
  rw [← map_pow]
  exact ClassGroup.mk0_eq_one_iff (I ^ m).property

/-- Disjoint union of actual point families represents multiplication
of their actual ideal classes. -/
theorem point_product_class_mul {k ι ι' : Type*}
    [Field k] [Fintype ι] [Fintype ι']
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (u v : ι → k) (u' v' : ι' → k) :
    pointProductClass P (Sum.elim u u') (Sum.elim v v') =
      pointProductClass P u v * pointProductClass P u' v' := by
  unfold pointProductClass
  rw [← map_mul]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (∏ j : ι ⊕ ι', pointIdeal P ((Sum.elim u u') j) ((Sum.elim v v') j)) =
    (∏ j : ι, pointIdeal P (u j) (v j)) * (∏ j : ι', pointIdeal P (u' j) (v' j))
  rw [Fintype.prod_sum_type]

#print axioms pointProductClass
#print axioms point_product_class_one_iff
#print axioms point_product_class_power_iff
#print axioms point_product_class_mul

end
end BealCM.FiveFibre.GeometricOdd
