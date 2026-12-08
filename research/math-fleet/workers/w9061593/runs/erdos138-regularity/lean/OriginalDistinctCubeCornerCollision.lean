import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

open Finset

namespace E138Regularity.GowersIndicatorTransfer

/-- Difference of two actual cube corner sums in the original group. -/
def cornerDifference {I G : Type*} [AddCommGroup G] (J K : Finset I) : (I → G) →+ G where
  toFun h := (∑ i ∈ J, h i) - ∑ i ∈ K, h i
  map_zero' := by simp
  map_add' f g := by
    simp only [Pi.add_apply, sum_add_distrib]
    abel

/-- A corner belonging to just one of the two masks gives a genuine
surjective direction, without a primality restriction on the group. -/
theorem distinct_corner_difference_surjective {I G : Type*} [AddCommGroup G]
    (J K : Finset I) (different : J ≠ K) :
    Function.Surjective (cornerDifference (G := G) J K) := by
  classical
  have either : (∃ i, i ∈ J ∧ i ∉ K) ∨ (∃ i, i ∈ K ∧ i ∉ J) := by
    by_contra none
    push_neg at none
    exact different (Finset.ext fun i => ⟨none.1 i, none.2 i⟩)
  intro y
  rcases either with ⟨i,inside,outside⟩ | ⟨i,inside,outside⟩
  · refine ⟨fun j => if j = i then y else 0, ?_⟩
    change (∑ j ∈ J, if j = i then y else 0) - (∑ j ∈ K, if j = i then y else 0) = y
    simp [inside, outside]
  · refine ⟨fun j => if j = i then -y else 0, ?_⟩
    change (∑ j ∈ J, if j = i then -y else 0) - (∑ j ∈ K, if j = i then -y else 0) = y
    simp [inside, outside]

/-- Exactly one inverse-group-cardinal fraction of the original
increments gives coincidence for two distinct corners. The integral
multiplicative identity avoids any division or positivity convention. -/
theorem true_two_corner_collision_count {I G : Type*} [AddCommGroup G]
    (J K : Finset I) (different : J ≠ K) :
    Nat.card (I → G) = Nat.card G * Nat.card (cornerDifference (G := G) J K).ker := by
  let D := cornerDifference (G := G) J K
  have surj : Function.Surjective D := distinct_corner_difference_surjective J K different
  have eq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective D surj).toEquiv
  calc
    _ = Nat.card ((I → G) ⧸ D.ker) * Nat.card D.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker
    _ = _ := congrArg (fun z => z * Nat.card D.ker) eq

end E138Regularity.GowersIndicatorTransfer
