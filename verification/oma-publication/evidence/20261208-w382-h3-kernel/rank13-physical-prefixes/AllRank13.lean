import Prefix2
import Prefix3
import Prefix4
import Prefix5
import Prefix6
import Prefix7
import Prefix8
import Prefix9
import Prefix10
import Prefix11
import Prefix12
import Prefix13
import Prefix14

namespace OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank13
open OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree
open OMA.Erdos142P23Suffix.FourTermInterval
open OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_0 : choose 22 front 20 13 0 (nextBoard 0) = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_2 : choose 22 front 20 12 4398046511104 (nextBoard 4398046511104) = true := by
  apply join 19 11 4398046511104
  · exact p4_2
  · exact fun _ => p4_3

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p2_0 : choose 22 front 21 13 0 (nextBoard 0) = true := by
  apply join 20 12 0
  · exact p3_0
  · exact fun _ => p3_2

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_4 : choose 22 front 20 12 8796093022208 (nextBoard 8796093022208) = true := by
  apply join 19 11 8796093022208
  · exact p4_4
  · exact fun _ => p4_5

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_6 : choose 22 front 20 11 13194139533312 (nextBoard 13194139533312) = true := by
  apply join 19 10 13194139533312
  · exact p4_6
  · exact fun _ => p4_7

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p2_4 : choose 22 front 21 12 8796093022208 (nextBoard 8796093022208) = true := by
  apply join 20 11 8796093022208
  · exact p3_4
  · exact fun _ => p3_6

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p1_0 : choose 22 front 22 13 0 (nextBoard 0) = true := by
  apply join 21 12 0
  · exact p2_0
  · exact fun _ => p2_4

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_8 : choose 22 front 20 12 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 19 11 17592186044416
  · exact p4_8
  · exact fun _ => p4_9

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_10 : choose 22 front 20 11 21990232555520 (nextBoard 21990232555520) = true := by
  apply join 19 10 21990232555520
  · exact p4_10
  · exact fun _ => p4_11

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p2_8 : choose 22 front 21 12 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 20 11 17592186044416
  · exact p3_8
  · exact fun _ => p3_10

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_12 : choose 22 front 20 11 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 19 10 26388279066624
  · exact p4_12
  · exact fun _ => p4_13

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p3_14 : choose 22 front 20 10 30786325577728 (nextBoard 30786325577728) = true := by
  apply join 19 9 30786325577728
  · exact p4_14
  · intro h
    exact False.elim ((by decide +kernel : (nextBoard 30786325577728).testBit 41 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p2_12 : choose 22 front 21 11 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 20 10 26388279066624
  · exact p3_12
  · exact fun _ => p3_14

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p1_8 : choose 22 front 22 12 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 21 11 17592186044416
  · exact p2_8
  · exact fun _ => p2_12

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem p0_0 : choose 22 front 23 13 0 (nextBoard 0) = true := by
  apply join 22 12 0
  · exact p1_0
  · exact fun _ => p1_8

theorem all_words {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (suffix : count s 22 23 = 13) : ∃ word, word ∈ inventory.words ∧ Known s word := by
  refine rank_covers free left 13 suffix inventory.has ?_ p0_0
  intro word held hit
  exact ⟨word, inventory.has_mem word hit, held⟩
#print axioms all_words
end OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank13
