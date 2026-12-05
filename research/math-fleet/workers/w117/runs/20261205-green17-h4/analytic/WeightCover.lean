import WeightPart0
import WeightPart1
import WeightPart2
import WeightPart3
import WeightPart4
import WeightPart5
import WeightPart6
import WeightPart7
import WeightPart8
import WeightPart9
import WeightPart10
import WeightPart11
import WeightPart12
import WeightPart13
import WeightPart14
import WeightPart15
import WeightPart16
import WeightPart17

namespace Green17Weights

private theorem all_blocks (k : Fin 18) : block k.val = true := by
  obtain ⟨k,hk⟩ := k
  have cs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases cs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · exact capacity0
  · exact capacity1
  · exact capacity2
  · exact capacity3
  · exact capacity4
  · exact capacity5
  · exact capacity6
  · exact capacity7
  · exact capacity8
  · exact capacity9
  · exact capacity10
  · exact capacity11
  · exact capacity12
  · exact capacity13
  · exact capacity14
  · exact capacity15
  · exact capacity16
  · exact capacity17

theorem capacity (i : Fin 278) : load rows i.val ≤ 1832 := by
  let k : Fin 18 := ⟨i.val/16, by omega⟩
  have good := all_blocks k
  have h := List.all_eq_true.mp good (i.val%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (load rows (i.val/16*16+i.val%16) ≤ 1832) = true at h
  rw [show i.val/16*16+i.val%16 = i.val by omega] at h
  exact of_decide_eq_true h

#print axioms capacity
end Green17Weights
