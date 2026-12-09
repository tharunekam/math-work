import FiveGenericOddPoints
import FiveLocalizedOddTorsion
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower LocalizedTorsion

/-- Every nonzero ideal of the actual geometric affine quadratic curve
is a finite product of its actual point ideals, with multiplicity. -/
theorem geometric_ideal_point_product {k : Type*}
    [Field k] [IsAlgClosed k] (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (I : Ideal (doubleCover P)) (nonzero : I ≠ ⊥) :
    ∃ (n : ℕ) (u v : Fin n → k),
      (∀ j, (v j) ^ 2 = P.eval (u j)) ∧
      I = ∏ j : Fin n, pointIdeal P (u j) (v j) := by
  classical
  let factors := UniqueFactorizationMonoid.normalizedFactors I
  let n := factors.card
  let e : Fin n ≃ factors := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Multiset.card_coe])
  let prime : Fin n → Ideal (doubleCover P) := fun j => (e j : Ideal (doubleCover P))
  have maximal (j : Fin n) : (prime j).IsMaximal := by
    have member : prime j ∈ UniqueFactorizationMonoid.normalizedFactors I :=
      Multiset.coe_mem (x := e j)
    obtain ⟨isPrime, contained⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp member
    exact isPrime.isMaximal (fun zero =>
      nonzero (le_bot_iff.mp (zero ▸ contained)))
  have point (j : Fin n) :
      ∃ u v : k, v ^ 2 = P.eval u ∧ prime j = pointIdeal P u v := by
    have : (prime j).IsMaximal := maximal j
    exact maximal_is_point P (prime j)
  choose u v equations ideals using point
  refine ⟨n, u, v, equations, ?_⟩
  calc
    I = factors.prod := (Ideal.prod_normalizedFactors_eq_self nonzero).symm
    _ = ∏ q : factors, (q : Ideal (doubleCover P)) := Multiset.prod_eq_prod_coe factors
    _ = ∏ j : Fin n, prime j := (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = ∏ j : Fin n, pointIdeal P (u j) (v j) :=
      Finset.prod_congr rfl (fun j _ => ideals j)

/-- Every actual geometric affine ideal class has a finite positive
point-product representative. -/
theorem geometric_class_point_product {k : Type*}
    [Field k] [IsAlgClosed k] (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (D : ClassGroup (doubleCover P)) :
    ∃ (n : ℕ) (u v : Fin n → k),
      (∀ j, (v j) ^ 2 = P.eval (u j)) ∧
      ∃ nonzero : (∏ j : Fin n, pointIdeal P (u j) (v j)) ≠ ⊥,
        D = ClassGroup.mk0 ⟨∏ j : Fin n, pointIdeal P (u j) (v j),
          mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩ := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  have nonzero : I.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  obtain ⟨n, u, v, points, product⟩ := geometric_ideal_point_product P I.val nonzero
  have product_nonzero : (∏ j : Fin n, pointIdeal P (u j) (v j)) ≠ ⊥ := by
    rw [← product]
    exact nonzero
  refine ⟨n, u, v, points, product_nonzero, ?_⟩
  apply congrArg ClassGroup.mk0
  exact Subtype.ext product

/-- Every class on the actual geometric ordinate open comes from a
finite positive affine point product through the actual localization map. -/
theorem geometric_open_class_point_product {k S : Type*}
    [Field k] [IsAlgClosed k] (P : k[X]) [IsDedekindDomain (doubleCover P)]
    [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (D : ClassGroup S) :
    ∃ (n : ℕ) (u v : Fin n → k),
      (∀ j, (v j) ^ 2 = P.eval (u j)) ∧
      ∃ nonzero : (∏ j : Fin n, pointIdeal P (u j) (v j)) ≠ ⊥,
        D = ClassGroup.extendedHom (doubleCover P) S
          (ClassGroup.mk0 ⟨∏ j : Fin n, pointIdeal P (u j) (v j),
            mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩) := by
  obtain ⟨C, rfl⟩ := extension_surjective (doubleCover P) S
    (Submonoid.powers (ycoord P)) D
  obtain ⟨n, u, v, points, nonzero, equality⟩ := geometric_class_point_product P C
  exact ⟨n, u, v, points, nonzero,
    congrArg (ClassGroup.extendedHom (doubleCover P) S) equality⟩

#print axioms geometric_ideal_point_product
#print axioms geometric_class_point_product
#print axioms geometric_open_class_point_product

end
end BealCM.FiveFibre.GeometricOdd
