import PackedFree

namespace Erdos142Interval90.BalancedAttainment
open FourTermInterval

def parentBoard : Nat := 1146619972325717625661873243

def sharpBoard : Nat := 1146619972325708279813037147

/-- Test one unordered pair of removed sites in the 42-point parent. -/
def removalWorks (pair : Nat × Nat) : Bool :=
  let (i,j) := pair
  decide (i < j) && parentBoard.testBit i && parentBoard.testBit j &&
    PackedFree.check 90 (parentBoard ^^^ (2^i ||| 2^j))

def removals : List (Nat × Nat) :=
  (List.range 90).flatMap (fun i => (List.range 90).map (fun j => (i,j)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem only_removal : removals.filter removalWorks = [(39,43)] := by decide +kernel

theorem sharp : Free sharpBoard.testBit 90 ∧ count sharpBoard.testBit 0 45 = 19 ∧
    count sharpBoard.testBit 45 45 = 21 ∧ count sharpBoard.testBit 0 90 = 40 := by
  exact ⟨PackedFree.sound _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem removed : parentBoard ^^^ (2^39 ||| 2^43) = sharpBoard := by decide +kernel

#print axioms only_removal
#print axioms sharp
#print axioms removed
end Erdos142Interval90.BalancedAttainment
