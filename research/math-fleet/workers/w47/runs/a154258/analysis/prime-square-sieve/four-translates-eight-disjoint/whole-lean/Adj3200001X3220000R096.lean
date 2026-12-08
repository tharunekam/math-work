import AdjacentEightKernel
import Adj3200001X3220000P284
import Adj3200001X3220000P285

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214147 : List Entry := [⟨2,8,7,10330740937421⟩,⟨3,2,6,10330740937547⟩,⟨11,5,12,10330740916879⟩,⟨27,13,3,10330740937399⟩,⟨2,14,8,10330740936793⟩,⟨3,12,4,10330740937459⟩,⟨11,24,5,10330740891227⟩,⟨27,11,9,10330740936391⟩]
private theorem at3214147 : Packed 3214147 :=
  packed_of_table table3214147 (by decide +kernel) ⟨p10330740937421,p10330740937547,p10330740916879,p10330740937399,p10330740936793,p10330740937459,p10330740891227,p10330740936391,True.intro⟩ (by decide +kernel)

theorem span3214147 {m : ℕ} (lo : 3214147 ≤ m) (hi : m < 3214171) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214147
  · simpa only [same] using at3214147
  · exact False.elim (no_prime_in_gap (start:=3214148) (ds:=[2,3,2,61,2,37,2,3,2,29,2,13,2,3,2,211,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214171 : List Entry := [⟨2,5,4,10330895217229⟩,⟨3,6,5,10330895217211⟩,⟨11,10,3,10330895217193⟩,⟨27,8,12,10330895196511⟩,⟨2,2,7,10330895217073⟩,⟨3,17,6,10330895215583⟩,⟨11,9,8,10330895216777⟩,⟨27,3,13,10330895162977⟩]
private theorem at3214171 : Packed 3214171 :=
  packed_of_table table3214171 (by decide +kernel) ⟨p10330895217229,p10330895217211,p10330895217193,p10330895196511,p10330895217073,p10330895215583,p10330895216777,p10330895162977,True.intro⟩ (by decide +kernel)

theorem span3214171 {m : ℕ} (lo : 3214171 ≤ m) (hi : m < 3214187) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214171
  · simpa only [same] using at3214171
  · exact False.elim (no_prime_in_gap (start:=3214172) (ds:=[2,3,2,5,2,1459,2,3,2,23,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214187 : List Entry := [⟨2,17,5,10330998069349⟩,⟨3,5,6,10330998070903⟩,⟨11,15,2,10330998070369⟩,⟨27,13,9,10330998069607⟩,⟨2,10,13,10330998016627⟩,⟨3,11,3,10330998070879⟩,⟨11,7,12,10330998050231⟩,⟨27,3,10,10330998067969⟩]
private theorem at3214187 : Packed 3214187 :=
  packed_of_table table3214187 (by decide +kernel) ⟨p10330998069349,p10330998070903,p10330998070369,p10330998069607,p10330998016627,p10330998070879,p10330998050231,p10330998067969,True.intro⟩ (by decide +kernel)

theorem span3214187 {m : ℕ} (lo : 3214187 ≤ m) (hi : m < 3214199) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214187
  · simpa only [same] using at3214187
  · exact False.elim (no_prime_in_gap (start:=3214188) (ds:=[2,11,2,3,2,1373,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214199 : List Entry := [⟨2,10,4,10331075211539⟩,⟨3,6,7,10331075211427⟩,⟨11,3,8,10331075211169⟩,⟨27,2,6,10331075211563⟩,⟨2,17,5,10331075209981⟩,⟨3,21,10,10331075197633⟩,⟨11,18,11,10331075201107⟩,⟨27,20,12,10331075184127⟩]
private theorem at3214199 : Packed 3214199 :=
  packed_of_table table3214199 (by decide +kernel) ⟨p10331075211539,p10331075211427,p10331075211169,p10331075211563,p10331075209981,p10331075197633,p10331075201107,p10331075184127,True.intro⟩ (by decide +kernel)

theorem span3214199 {m : ℕ} (lo : 3214199 ≤ m) (hi : m < 3214201) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214199
  · simpa only [same] using at3214199
  · exact False.elim (no_prime_in_gap (start:=3214200) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214201 : List Entry := [⟨2,2,4,10331088068393⟩,⟨3,7,3,10331088068387⟩,⟨11,10,6,10331088068293⟩,⟨27,18,10,10331088062819⟩,⟨2,4,11,10331088060479⟩,⟨3,3,7,10331088068233⟩,⟨11,12,2,10331088068267⟩,⟨27,26,9,10331087945879⟩]
private theorem at3214201 : Packed 3214201 :=
  packed_of_table table3214201 (by decide +kernel) ⟨p10331088068393,p10331088068387,p10331088068293,p10331088062819,p10331088060479,p10331088068233,p10331088068267,p10331087945879,True.intro⟩ (by decide +kernel)

theorem span3214201 {m : ℕ} (lo : 3214201 ≤ m) (hi : m < 3214213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214201
  · simpa only [same] using at3214201
  · exact False.elim (no_prime_in_gap (start:=3214202) (ds:=[2,3,2,5,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214213 : List Entry := [⟨2,2,7,10331165209201⟩,⟨3,11,3,10331165209279⟩,⟨11,21,8,10331165197993⟩,⟨27,14,9,10331165207863⟩,⟨2,17,5,10331165207749⟩,⟨3,3,13,10331165155081⟩,⟨11,5,12,10331165188639⟩,⟨27,15,10,10331165205761⟩]
private theorem at3214213 : Packed 3214213 :=
  packed_of_table table3214213 (by decide +kernel) ⟨p10331165209201,p10331165209279,p10331165197993,p10331165207863,p10331165207749,p10331165155081,p10331165188639,p10331165205761,True.intro⟩ (by decide +kernel)

theorem span3214213 {m : ℕ} (lo : 3214213 ≤ m) (hi : m < 3214223) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214213
  · simpa only [same] using at3214213
  · exact False.elim (no_prime_in_gap (start:=3214214) (ds:=[2,3,2,241,2,1433,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214223 : List Entry := [⟨2,16,2,10331229492743⟩,⟨3,12,8,10331229493147⟩,⟨11,23,6,10331229465019⟩,⟨27,18,7,10331229491003⟩,⟨2,17,10,10331229489109⟩,⟨3,3,11,10331229485809⟩,⟨11,25,9,10331229417559⟩,⟨27,22,3,10331229476041⟩]
private theorem at3214223 : Packed 3214223 :=
  packed_of_table table3214223 (by decide +kernel) ⟨p10331229492743,p10331229493147,p10331229465019,p10331229491003,p10331229489109,p10331229485809,p10331229417559,p10331229476041,True.intro⟩ (by decide +kernel)

theorem span3214223 {m : ℕ} (lo : 3214223 ≤ m) (hi : m < 3214229) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214223
  · simpa only [same] using at3214223
  · exact False.elim (no_prime_in_gap (start:=3214224) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214229 : List Entry := [⟨2,10,4,10331268064379⟩,⟨3,15,2,10331268063833⟩,⟨11,12,5,10331268064283⟩,⟨27,5,9,10331268063307⟩,⟨2,7,7,10331268064261⟩,⟨3,19,6,10331268060199⟩,⟨11,3,8,10331268064009⟩,⟨27,17,3,10331268062867⟩]
private theorem at3214229 : Packed 3214229 :=
  packed_of_table table3214229 (by decide +kernel) ⟨p10331268064379,p10331268063833,p10331268064283,p10331268063307,p10331268064261,p10331268060199,p10331268064009,p10331268062867,True.intro⟩ (by decide +kernel)

theorem span3214229 {m : ℕ} (lo : 3214229 ≤ m) (hi : m < 3214231) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214229
  · simpa only [same] using at3214229
  · exact False.elim (no_prime_in_gap (start:=3214230) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214231 : List Entry := [⟨2,10,7,10331280921139⟩,⟨3,6,4,10331280921347⟩,⟨11,3,8,10331280920929⟩,⟨27,5,6,10331280921319⟩,⟨2,4,11,10331280913439⟩,⟨3,14,9,10331280919831⟩,⟨11,15,2,10331280920761⟩,⟨27,17,3,10331280919787⟩]
private theorem at3214231 : Packed 3214231 :=
  packed_of_table table3214231 (by decide +kernel) ⟨p10331280921139,p10331280921347,p10331280920929,p10331280921319,p10331280913439,p10331280919831,p10331280920761,p10331280919787,True.intro⟩ (by decide +kernel)

theorem span3214231 {m : ℕ} (lo : 3214231 ≤ m) (hi : m < 3214247) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214231
  · simpa only [same] using at3214231
  · exact False.elim (no_prime_in_gap (start:=3214232) (ds:=[2,3,2,5,2,13,2,3,2,17,2,127,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214247 : List Entry := [⟨2,7,10,10331383773973⟩,⟨3,2,6,10331383776947⟩,⟨11,15,8,10331383775969⟩,⟨27,19,9,10331383771699⟩,⟨2,20,5,10331383770221⟩,⟨3,12,4,10331383776859⟩,⟨11,5,12,10331383756279⟩,⟨27,21,7,10331383765921⟩]
private theorem at3214247 : Packed 3214247 :=
  packed_of_table table3214247 (by decide +kernel) ⟨p10331383773973,p10331383776947,p10331383775969,p10331383771699,p10331383770221,p10331383776859,p10331383756279,p10331383765921,True.intro⟩ (by decide +kernel)

theorem span3214247 {m : ℕ} (lo : 3214247 ≤ m) (hi : m < 3214271) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214247
  · simpa only [same] using at3214247
  · exact False.elim (no_prime_in_gap (start:=3214248) (ds:=[2,19,2,3,2,7,2,5,2,3,2,1087,2,59,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
