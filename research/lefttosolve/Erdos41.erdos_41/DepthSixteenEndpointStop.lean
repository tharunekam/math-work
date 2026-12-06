module
prelude
public import DepthSixteen395Upper
public import FrontierInsertionIff
import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace Erdos41.DepthSixteenEndpointStop

open DepthSixteen395Upper

set_option maxHeartbeats 0 in
private theorem packed :
    ((FrontierBitset.blocked row >>> 2715) &&& (2^2143-1)) = (2^2143-1) := by
  decide +kernel

theorem blocked_before_4858 (x : Nat) (lo : 2715≤x) (hi : x≤4857) :
    (FrontierBitset.blocked row).testBit x=true := by
  let i := x-2715
  have small : i<2143 := by dsimp [i]; omega
  have idx : 2715+i=x := by dsimp [i]; omega
  have one : (2^2143-1 : Nat).testBit i=true := by
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true small]
  have h := congrArg (fun z : Nat => z.testBit i) packed
  simpa only [Nat.testBit_and,Nat.testBit_shiftRight,one,Bool.and_true,idx] using h

theorem blocked_at (x : Nat) (lo : 2715≤x) (hi : x≤3369) :
    (FrontierBitset.blocked row).testBit x=true :=
  blocked_before_4858 x lo (by omega)

/-- The first admissible seventeenth site over this fixed optimum is exactly 4858. -/
theorem first_legal :
    PrefixTransplant.B3 (fun a => a∈4858::row) ∧
    ∀ x, 2714<x → PrefixTransplant.B3 (fun a => a∈x::row) → 4858≤x := by
  have above (x : Nat) (hx : 2714<x) : ∀ a∈row, a<x := by
    intro a ha
    simp [DepthSixteen395Upper.row] at ha
    omega
  constructor
  · apply (FrontierInsertionIff.insert_iff row 4858 0 (by decide)
      DepthSixteen395Upper.row_b3 (above 4858 (by decide))).mpr
    decide +kernel
  · intro x hx hp
    apply Nat.le_of_not_gt
    intro hi
    have single := ((FrontierInsertionIff.insert_iff row x 0 (by decide)
      DepthSixteen395Upper.row_b3 (above x hx)).mp hp).1
    exact Bool.noConfusion ((blocked_before_4858 x (by omega) (by omega)).symm.trans single)

/-- The verified optimum witness has no seventeenth site at the same price. -/
theorem no_seventeenth (x : Nat) (lo : 2714<x) (upper : 576*x≤395*17^3) :
    ¬ PrefixTransplant.B3 (fun a => a∈x::row) := by
  intro completed
  have above : ∀ a∈row, a<x := by
    intro a ha
    simp [DepthSixteen395Upper.row] at ha
    omega
  have single := ((FrontierInsertionIff.insert_iff row x 0 (by decide)
      DepthSixteen395Upper.row_b3 above).mp completed).1
  change 576*x≤1940635 at upper
  have bad : true=false := (blocked_at x (by omega) (by omega)).symm.trans single
  exact Bool.noConfusion bad

end Erdos41.DepthSixteenEndpointStop
#print axioms Erdos41.DepthSixteenEndpointStop.blocked_at
#print axioms Erdos41.DepthSixteenEndpointStop.no_seventeenth

#print axioms Erdos41.DepthSixteenEndpointStop.first_legal
