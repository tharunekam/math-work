import BalancedAttainment
import PackedFreeComplete

namespace Erdos142Interval90.BalancedAttainment
open FourTermInterval

/-- Inside this parent, every two-site deletion giving a progression-free
board deletes precisely sites 40 and 44 in one-based numbering. -/
theorem unique_deletion {i j : Nat} (lt : i < j) (inside : j < 90)
    (first : parentBoard.testBit i = true) (second : parentBoard.testBit j = true)
    (free : Free (parentBoard ^^^ (2^i ||| 2^j)).testBit 90) :
    i = 39 ∧ j = 43 := by
  have small : parentBoard ^^^ (2^i ||| 2^j) < 2^90 :=
    Nat.xor_lt_two_pow (by decide) (Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.pow_lt_pow_right (by decide) inside))
  have works : removalWorks (i,j) = true := by
    simp only [removalWorks, decide_eq_true lt, first, second,
      PackedFree.check_of_free small free, Bool.and_self]
  have listed : (i,j) ∈ removals.filter removalWorks := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_range.mpr inside,rfl⟩⟩,works⟩
  rw [only_removal] at listed
  have equality : (i,j) = (39,43) := List.mem_singleton.mp listed
  exact ⟨congrArg Prod.fst equality, congrArg Prod.snd equality⟩

#print axioms unique_deletion
end Erdos142Interval90.BalancedAttainment
