import PhysicalScorePages
import ImplicitTwelve

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval FourTermInterval.GroupedMask Erdos142Interval90.ImplicitTwelve

theorem oracle : Oracle 23 cap23 := cap23_upper

def pair (board goal : Nat) : Bool :=
  decide (cap23 (block board 45 22) + cap23 (block board 67 23) ≤ goal)

theorem pair_sound {s : Nat → Bool} {board goal : Nat} (free : Free s 90)
    (support : Supports s board) (yes : pair board goal = true) : count s 45 45 ≤ goal := by
  have a := block_upper (start:=45) (length:=22) (word:=board) oracle free (by decide) (by decide)
    (fun i _ hi on => support i (by omega) on)
  have b := block_upper (start:=67) (length:=23) (word:=board) oracle free (by decide) (by decide)
    (fun i _ hi on => support i (by omega) on)
  have sum := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at sum
  have c : cap23 (block board 45 22) + cap23 (block board 67 23) ≤ goal := of_decide_eq_true yes
  omega

end Erdos142Interval90.PhysicalScore
