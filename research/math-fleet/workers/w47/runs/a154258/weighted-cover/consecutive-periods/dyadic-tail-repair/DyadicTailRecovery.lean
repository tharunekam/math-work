module
prelude
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace A154258.DyadicTail

/-- A deletion bound on the entire measured space remains an upper bound
    for deletions in an arbitrary subset. All quantities use the same units. -/
theorem recover_localized_survivors
    (prefixCount survivors lost oldAllowance defect saving bonus : Nat)
    (hPartition : prefixCount ≤ survivors + lost)
    (hAbsolute : lost + saving ≤ oldAllowance + defect)
    (hRepair : defect + bonus ≤ saving) :
    prefixCount + bonus ≤ survivors + oldAllowance := by
  have hCombined : (lost + bonus) + defect ≤ oldAllowance + defect := calc
    (lost + bonus) + defect = lost + (defect + bonus) := by
      rw [Nat.add_assoc, Nat.add_comm bonus defect]
    _ ≤ lost + saving := Nat.add_le_add_left hRepair _
    _ ≤ oldAllowance + defect := hAbsolute
  have hLost : lost + bonus ≤ oldAllowance := Nat.le_of_add_le_add_right hCombined
  calc
    prefixCount + bonus ≤ (survivors + lost) + bonus := Nat.add_le_add_right hPartition _
    _ = survivors + (lost + bonus) := Nat.add_assoc _ _ _
    _ ≤ survivors + oldAllowance := Nat.add_le_add_left hLost _

/-- Prove positivity of a restricted survivor count by a strict local surplus. -/
theorem positive_restricted_survivors
    (prefixCount survivors lost oldAllowance defect saving bonus : Nat)
    (hPartition : prefixCount ≤ survivors + lost)
    (hAbsolute : lost + saving ≤ oldAllowance + defect)
    (hRepair : defect + bonus ≤ saving)
    (hStrict : oldAllowance < prefixCount + bonus) : 0 < survivors := by
  have h := recover_localized_survivors prefixCount survivors lost oldAllowance
    defect saving bonus hPartition hAbsolute hRepair
  cases survivors with
  | zero =>
    simp at h
    exact False.elim ((Nat.not_lt_of_ge h) hStrict)
  | succ n => exact Nat.zero_lt_succ n

theorem even_budget :
    5296 * (2^60 / 262144) + 181858004956782 =
      (18 * 670220511199830 - 224 * (2^60 / 16777216)) +
      (15 * 878237318474622 - 15 * 424 * (2^60 / 4194304)) := by decide

theorem odd_budget :
    5088 * (2^60 / 262144) + 1063666330433134 =
      (18 * 670220511199830 - 224 * (2^60 / 16777216)) +
      (15 * 878237318474622 - 15 * 432 * (2^60 / 4194304)) := by decide

theorem even_least_budget :
    583 * 2^60 + 4096 * (148570814888488195 + 181858004956782) ≤ 1112 * 2^60 ∧
    1112 * 2^60 < 584 * 2^60 + 4096 * (148570814888488195 + 181858004956782) := by decide

theorem odd_least_budget :
    579 * 2^60 + 4096 * (148801162574507267 + 1063666330433134) ≤ 1112 * 2^60 ∧
    1112 * 2^60 < 580 * 2^60 + 4096 * (148801162574507267 + 1063666330433134) := by decide

#print axioms recover_localized_survivors
#print axioms positive_restricted_survivors
#print axioms even_budget
#print axioms odd_budget
#print axioms even_least_budget
#print axioms odd_least_budget
end A154258.DyadicTail
