import PackedLeftVisit
import TailDictionaryData

namespace Erdos142Interval90.PackedLeft.Full
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.TailDictionary

def checkRank (k : Nat) : Bool := runFamily (entry k).members k ImplicitTwelve.good

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkRank 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkRank 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkRank 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkRank 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkRank 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkRank 14 = true := by decide +kernel

private theorem checked (k : Nat) (lo : 9 ≤ k) (hi : k ≤ 14) : checkRank k = true := by
  have cases : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases cases with h|h|h|h|h|h <;> subst k
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14

theorem exact_twenty_two {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22) :
    count s 0 90 ≤ 40 := by
  let k := count s 22 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  have lo : 9 ≤ k := by omega
  have right := by_family (entry k).members free left k rfl
    (fun _ legal eq => TailDictionary.contains legal eq lo hi) (checked k lo hi)
  have whole := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at whole
  omega

#print axioms exact_twenty_two
end Erdos142Interval90.PackedLeft.Full
