import PhysicalScorePair

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval FourTermInterval.GroupedMask Erdos142Interval90.ImplicitTwelve

def cut (board width goal : Nat) : Bool :=
  decide (cap23 (block board 45 width) + cap23 (block board (45+width) (45-width)) ≤ goal)

theorem cut_sound {s : Nat → Bool} {board width goal : Nat}
    (first : width ≤ 23) (second : 45-width ≤ 23) (free : Free s 90)
    (support : Supports s board) (ok : cut board width goal = true) : count s 45 45 ≤ goal := by
  have a := block_upper (start:=45) (length:=width) (word:=board) oracle free (by omega) first
    (fun i _ hi on => support i (by omega) on)
  have b := block_upper (start:=45+width) (length:=45-width) (word:=board) oracle free
    (by omega) second (fun i _ hi on => support i (by omega) on)
  have joined := count_append s 45 width (45-width)
  rw [show width+(45-width)=45 by omega] at joined
  have c : cap23 (block board 45 width) + cap23 (block board (45+width) (45-width)) ≤ goal :=
    of_decide_eq_true ok
  omega

def eitherCut (board goal : Nat) := pair board goal || cut board 23 goal

theorem either_sound {s : Nat → Bool} {board goal : Nat} (free : Free s 90)
    (support : Supports s board) (yes : eitherCut board goal = true) : count s 45 45 ≤ goal := by
  rcases Bool.or_eq_true.mp yes with left | right
  · exact pair_sound free support left
  · exact cut_sound (by decide) (by decide) free support right

end Erdos142Interval90.PhysicalScore
