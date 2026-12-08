import AdjacentEightKernel
import Adj3200001X3220000P285

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214271 : List Entry := [⟨2,7,8,10331538060989⟩,⟨3,14,3,10331538061063⟩,⟨11,12,5,10331538061283⟩,⟨27,15,10,10331538057833⟩,⟨2,17,4,10331538059837⟩,⟨3,18,2,10331538058859⟩,⟨11,4,9,10331538060293⟩,⟨27,9,11,10331538053513⟩]
private theorem at3214271 : Packed 3214271 :=
  packed_of_table table3214271 (by decide +kernel) ⟨p10331538060989,p10331538061063,p10331538061283,p10331538057833,p10331538059837,p10331538058859,p10331538060293,p10331538053513,True.intro⟩ (by decide +kernel)

theorem span3214271 {m : ℕ} (lo : 3214271 ≤ m) (hi : m < 3214279) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214271
  · simpa only [same] using at3214271
  · exact False.elim (no_prime_in_gap (start:=3214272) (ds:=[2,23,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3214279 : List Entry := [⟨2,4,2,10331589489839⟩,⟨3,3,4,10331589489833⟩,⟨11,2,6,10331589489787⟩,⟨27,15,5,10331589489233⟩,⟨2,10,10,10331589486763⟩,⟨3,12,8,10331589489259⟩,⟨11,20,9,10331589481931⟩,⟨27,19,3,10331589485683⟩]
private theorem at3214279 : Packed 3214279 :=
  packed_of_table table3214279 (by decide +kernel) ⟨p10331589489839,p10331589489833,p10331589489787,p10331589489233,p10331589486763,p10331589489259,p10331589481931,p10331589485683,True.intro⟩ (by decide +kernel)

theorem span3214279 {m : ℕ} (lo : 3214279 ≤ m) (hi : m < 3214313) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214279
  · simpa only [same] using at3214279
  · exact False.elim (no_prime_in_gap (start:=3214280) (ds:=[2,3,2,47,2,5,2,3,2,13,2,53,2,3,2,5,2,31,2,3,2,37,2,179,2,3,2,389,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214313 : List Entry := [⟨2,11,4,10331808061873⟩,⟨3,6,2,10331808061963⟩,⟨11,9,5,10331808061921⟩,⟨27,19,3,10331808057811⟩,⟨2,7,11,10331808054037⟩,⟨3,2,6,10331808061907⟩,⟨11,8,9,10331808060803⟩,⟨27,22,12,10331808023549⟩]
private theorem at3214313 : Packed 3214313 :=
  packed_of_table table3214313 (by decide +kernel) ⟨p10331808061873,p10331808061963,p10331808061921,p10331808057811,p10331808054037,p10331808061907,p10331808060803,p10331808023549,True.intro⟩ (by decide +kernel)

theorem span3214313 {m : ℕ} (lo : 3214313 ≤ m) (hi : m < 3214327) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214313
  · simpa only [same] using at3214313
  · exact False.elim (no_prime_in_gap (start:=3214314) (ds:=[2,5,2,3,2,23,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214327 : List Entry := [⟨2,7,4,10331898062909⟩,⟨3,11,3,10331898062839⟩,⟨11,22,12,10331898024493⟩,⟨27,13,9,10331898061567⟩,⟨2,4,11,10331898055007⟩,⟨3,21,7,10331898051817⟩,⟨11,24,5,10331898016547⟩,⟨27,15,10,10331898059321⟩]
private theorem at3214327 : Packed 3214327 :=
  packed_of_table table3214327 (by decide +kernel) ⟨p10331898062909,p10331898062839,p10331898024493,p10331898061567,p10331898055007,p10331898051817,p10331898016547,p10331898059321,True.intro⟩ (by decide +kernel)

theorem span3214327 {m : ℕ} (lo : 3214327 ≤ m) (hi : m < 3214333) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214327
  · simpa only [same] using at3214327
  · exact False.elim (no_prime_in_gap (start:=3214328) (ds:=[2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3214333 : List Entry := [⟨2,17,5,10331936633269⟩,⟨3,9,7,10331936634689⟩,⟨11,10,6,10331936634781⟩,⟨27,13,9,10331936633527⟩,⟨2,4,11,10331936626967⟩,⟨3,6,10,10331936631859⟩,⟨11,2,12,10331936614163⟩,⟨27,19,3,10331936630731⟩]
private theorem at3214333 : Packed 3214333 :=
  packed_of_table table3214333 (by decide +kernel) ⟨p10331936633269,p10331936634689,p10331936634781,p10331936633527,p10331936626967,p10331936631859,p10331936614163,p10331936630731,True.intro⟩ (by decide +kernel)

theorem span3214333 {m : ℕ} (lo : 3214333 ≤ m) (hi : m < 3214349) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214333
  · simpa only [same] using at3214333
  · exact False.elim (no_prime_in_gap (start:=3214334) (ds:=[2,3,2,7,2,191,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214349 : List Entry := [⟨2,2,5,10332039493777⟩,⟨3,13,6,10332039493507⟩,⟨11,9,8,10332039493337⟩,⟨27,5,9,10332039492667⟩,⟨2,10,7,10332039493579⟩,⟨3,14,3,10332039493423⟩,⟨11,21,4,10332039482857⟩,⟨27,15,10,10332039490193⟩]
private theorem at3214349 : Packed 3214349 :=
  packed_of_table table3214349 (by decide +kernel) ⟨p10332039493777,p10332039493507,p10332039493337,p10332039492667,p10332039493579,p10332039493423,p10332039482857,p10332039490193,True.intro⟩ (by decide +kernel)

theorem span3214349 {m : ℕ} (lo : 3214349 ≤ m) (hi : m < 3214369) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214349
  · simpa only [same] using at3214349
  · exact False.elim (no_prime_in_gap (start:=3214350) (ds:=[2,7,2,3,2,5,2,643,2,3,2,467,2,19,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3214369 : List Entry := [⟨2,5,4,10332168068149⟩,⟨3,9,2,10332168068129⟩,⟨11,15,5,10332168067537⟩,⟨27,12,8,10332168067603⟩,⟨2,10,10,10332168065083⟩,⟨3,11,3,10332168068071⟩,⟨11,20,6,10332168061343⟩,⟨27,7,9,10332168067019⟩]
private theorem at3214369 : Packed 3214369 :=
  packed_of_table table3214369 (by decide +kernel) ⟨p10332168068149,p10332168068129,p10332168067537,p10332168067603,p10332168065083,p10332168068071,p10332168061343,p10332168067019,True.intro⟩ (by decide +kernel)

theorem span3214369 {m : ℕ} (lo : 3214369 ≤ m) (hi : m < 3214373) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214369
  · simpa only [same] using at3214369
  · exact False.elim (no_prime_in_gap (start:=3214370) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214373 : List Entry := [⟨2,4,2,10332193783127⟩,⟨3,6,5,10332193783099⟩,⟨11,2,9,10332193781983⟩,⟨27,15,10,10332193779521⟩,⟨2,11,8,10332193782601⟩,⟨3,3,7,10332193782961⟩,⟨11,25,6,10332193708051⟩,⟨27,24,4,10332193736779⟩]
private theorem at3214373 : Packed 3214373 :=
  packed_of_table table3214373 (by decide +kernel) ⟨p10332193783127,p10332193783099,p10332193781983,p10332193779521,p10332193782601,p10332193782961,p10332193708051,p10332193736779,True.intro⟩ (by decide +kernel)

theorem span3214373 {m : ℕ} (lo : 3214373 ≤ m) (hi : m < 3214381) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214373
  · simpa only [same] using at3214373
  · exact False.elim (no_prime_in_gap (start:=3214374) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214381 : List Entry := [⟨2,7,2,10332245213149⟩,⟨3,2,3,10332245213159⟩,⟨11,9,5,10332245213113⟩,⟨27,5,9,10332245212027⟩,⟨2,4,13,10332245158871⟩,⟨3,17,6,10332245211503⟩,⟨11,18,4,10332245210579⟩,⟨27,6,11,10332245205259⟩]
private theorem at3214381 : Packed 3214381 :=
  packed_of_table table3214381 (by decide +kernel) ⟨p10332245213149,p10332245213159,p10332245213113,p10332245212027,p10332245158871,p10332245211503,p10332245210579,p10332245205259,True.intro⟩ (by decide +kernel)

theorem span3214381 {m : ℕ} (lo : 3214381 ≤ m) (hi : m < 3214399) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214381
  · simpa only [same] using at3214381
  · exact False.elim (no_prime_in_gap (start:=3214382) (ds:=[2,3,2,5,2,11,2,3,2,449,2,7,2,3,2,53,2]) (by decide +kernel) (by omega) hi prime)

private def table3214399 : List Entry := [⟨2,4,2,10332360931199⟩,⟨3,13,6,10332360930907⟩,⟨11,15,7,10332360930433⟩,⟨27,19,3,10332360927043⟩,⟨2,16,10,10332360927191⟩,⟨3,10,9,10332360929993⟩,⟨11,18,8,10332360928187⟩,⟨27,3,14,10332360789097⟩]
private theorem at3214399 : Packed 3214399 :=
  packed_of_table table3214399 (by decide +kernel) ⟨p10332360931199,p10332360930907,p10332360930433,p10332360927043,p10332360927191,p10332360929993,p10332360928187,p10332360789097,True.intro⟩ (by decide +kernel)

theorem span3214399 {m : ℕ} (lo : 3214399 ≤ m) (hi : m < 3214417) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214399
  · simpa only [same] using at3214399
  · exact False.elim (no_prime_in_gap (start:=3214400) (ds:=[2,3,2,1319,2,5,2,3,2,11,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
