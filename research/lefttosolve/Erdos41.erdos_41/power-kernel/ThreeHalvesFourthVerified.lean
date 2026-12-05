module
prelude
public import ThreeHalvesFourthTail
public import ThreeHalvesFourthWindow47
public import TargetGapEightDirect

@[expose] public section
namespace Erdos41.ThreeHalvesFourthTail
open ThreeHalvesZero RationalPowerOrder

/-- Unconditional fourth-order classification on the exact infinite
integer-part sequence; both finite prerequisites are kernel theorems. -/
theorem b4_iff (m : Nat) : BH 4 (tail floorValue m) ↔ 21≤m := by
  apply classification TargetGapEightDirect.root
  rw [show window=ThreeHalvesFourthWindow47.row from by decide +kernel]
  exact ThreeHalvesFourthWindow47.finite_b4

end Erdos41.ThreeHalvesFourthTail
#print axioms Erdos41.ThreeHalvesFourthTail.b4_iff
