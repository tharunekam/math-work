import RootMoments
import ClassifierDistanceBalance

/-!
# Distance witness budgets from a maximal rooted tail

The maximality premise is explicit. At most four tail edges implies no
repeated distance witness. At most five implies at most one repeated pair.
Both conclusions follow from the second moment, with no search assumption.

Session sess-20261210-0059-a615.
-/
namespace Cage70.Geometry.Balance
open Erdos64Cage35 Finset

variable {n : ℕ} {R : Fin n → Fin n → Bool} {x : Fin n} {e : ℕ}

def collisionCost (R : Fin n → Fin n → Bool) (x : Fin n) : ℕ :=
  ∑ z, pointCount R x z * (pointCount R x z - 1)

def witnessSupport (R : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun z => 0 < pointCount R x z

theorem collision_budget (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4)
    (bound : ∀ l, R x l = true → rootEdges R x l ≤ e) :
    12 + collisionCost R x ≤ 3 * e := by
  by_contra! bad
  have many : 3 * e < 3 * (univ.filter fun u => distant R x u).card +
      ∑ z, pointCount R x z * (pointCount R x z - 1) := by
    rw [four]
    exact bad
  obtain ⟨l, hl, large⟩ := root_above h x many
  exact (Nat.not_lt_of_ge (bound l hl)) large

theorem point_budget (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4)
    (bound : ∀ l, R x l = true → rootEdges R x l ≤ e) (z : Fin n) :
    12 + pointCount R x z * (pointCount R x z - 1) ≤ 3 * e := by
  have one : pointCount R x z * (pointCount R x z - 1) ≤ collisionCost R x := by
    unfold collisionCost
    exact Finset.single_le_sum (f := fun w => pointCount R x w * (pointCount R x w - 1))
      (fun _ _ => Nat.zero_le _) (mem_univ z)
  have total := collision_budget h four bound
  omega

theorem cap_four (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4)
    (bound : ∀ l, R x l = true → rootEdges R x l ≤ 4) (z : Fin n) :
    (P R x z).card ≤ 1 := by
  change pointCount R x z ≤ 1
  have budget := point_budget h four bound z
  by_contra! bad
  have large : 2 * 1 ≤ pointCount R x z * (pointCount R x z - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem cap_five (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4)
    (bound : ∀ l, R x l = true → rootEdges R x l ≤ 5) (z : Fin n) :
    (P R x z).card ≤ 2 := by
  change pointCount R x z ≤ 2
  have budget := point_budget h four bound z
  by_contra! bad
  have large : 3 * 2 ≤ pointCount R x z * (pointCount R x z - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem support_term (k : ℕ) :
    2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1) := by
  by_cases hz : k = 0
  · simp [hz]
  rw [if_pos (by omega : 0 < k)]
  by_cases he : k = 1
  · simp [he]
  have step : 2 * (k - 1) ≤ k * (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem support_budget (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4)
    (bound : ∀ l, R x l = true → rootEdges R x l ≤ e) :
    36 ≤ 2 * (witnessSupport R x).card + 3 * e := by
  have low : 2 * (∑ z, pointCount R x z) ≤
      2 * (witnessSupport R x).card + collisionCost R x := by
    unfold witnessSupport collisionCost
    rw [Finset.card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => support_term (pointCount R x z)
  rw [sum_pointCount h, four] at low
  have total := collision_budget h four bound
  omega

theorem support_upper (h : ValidInc n R)
    (four : (univ.filter fun u => distant R x u).card = 4) :
    (witnessSupport R x).card ≤ 12 := by
  have upper : (witnessSupport R x).card ≤ ∑ z, pointCount R x z := by
    unfold witnessSupport
    rw [Finset.card_filter]
    refine Finset.sum_le_sum ?_
    intro z _
    split_ifs <;> omega
  rw [sum_pointCount h, four] at upper
  exact upper

end Cage70.Geometry.Balance
#print axioms Cage70.Geometry.Balance.collision_budget
#print axioms Cage70.Geometry.Balance.cap_four
#print axioms Cage70.Geometry.Balance.cap_five
#print axioms Cage70.Geometry.Balance.support_budget
#print axioms Cage70.Geometry.Balance.support_upper
