import ImplicitNineteen

namespace Erdos142Interval90.AdditionalWindows
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.ImplicitTwelve (Supports)

/-- A translated 23-site middle interval and its two margins partition the right half. -/
def partitions : List (List Nat) :=
  [[7,23,15], [4,23,18], [2,23,20], [9,23,13]]

def accept (cap : Nat → Nat) (board : Nat) : Bool :=
  partitions.any fun parts => decide (cost cap board 45 parts ≤ 19)

/-- Each selected site belongs to exactly one of the three intervals. -/
theorem sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool}
    {board : Nat} (free : Free s 90) (support : Supports s board)
    (closed : accept cap board = true) : count s 45 45 ≤ 19 := by
  have valid : partitions.all (fun parts =>
      decide (parts.sum = 45) && parts.all (fun n => decide (n ≤ 23))) = true := by decide
  obtain ⟨parts, listed, bounded⟩ := List.any_eq_true.mp closed
  obtain ⟨width, lengths⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp valid parts listed)
  have total := of_decide_eq_true width
  have small (n : Nat) (hn : n ∈ parts) : n ≤ 23 :=
    of_decide_eq_true (List.all_eq_true.mp lengths n hn)
  have estimate := partition_upper (word := board) oracle free parts 45 small (by omega)
    (fun i _ hi selected => support i (by omega) selected)
  exact Nat.le_trans (by simpa only [total] using estimate) (of_decide_eq_true bounded)

#print axioms sound
end Erdos142Interval90.AdditionalWindows
