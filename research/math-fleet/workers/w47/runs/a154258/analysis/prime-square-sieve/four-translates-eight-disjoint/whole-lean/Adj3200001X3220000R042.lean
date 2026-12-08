import AdjacentEightKernel
import Adj3200001X3220000P239
import Adj3200001X3220000P240

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206219 : List Entry := [⟨2,7,4,10279840275941⟩,⟨3,13,6,10279840275667⟩,⟨11,18,11,10279840265467⟩,⟨27,6,8,10279840275539⟩,⟨2,10,7,10279840275739⟩,⟨3,2,9,10279840274807⟩,⟨11,11,12,10279840255147⟩,⟨27,15,2,10279840275377⟩]
private theorem at3206219 : Packed 3206219 :=
  packed_of_table table3206219 (by decide +kernel) ⟨p10279840275941,p10279840275667,p10279840265467,p10279840275539,p10279840275739,p10279840274807,p10279840255147,p10279840275377,True.intro⟩ (by decide +kernel)

theorem span3206219 {m : ℕ} (lo : 3206219 ≤ m) (hi : m < 3206227) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206219
  · simpa only [same] using at3206219
  · exact False.elim (no_prime_in_gap (start:=3206220) (ds:=[2,61,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206227 : List Entry := [⟨2,7,4,10279891575509⟩,⟨3,14,9,10279891573999⟩,⟨11,9,7,10279891575337⟩,⟨27,5,6,10279891575487⟩,⟨2,17,5,10279891573909⟩,⟨3,11,12,10279891554707⟩,⟨11,12,10,10279891572371⟩,⟨27,13,3,10279891575319⟩]
private theorem at3206227 : Packed 3206227 :=
  packed_of_table table3206227 (by decide +kernel) ⟨p10279891575509,p10279891573999,p10279891575337,p10279891575487,p10279891573909,p10279891554707,p10279891572371,p10279891575319,True.intro⟩ (by decide +kernel)

theorem span3206227 {m : ℕ} (lo : 3206227 ≤ m) (hi : m < 3206239) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206227
  · simpa only [same] using at3206227
  · exact False.elim (no_prime_in_gap (start:=3206228) (ds:=[2,3,2,7,2,73,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3206239 : List Entry := [⟨2,16,10,10279968521111⟩,⟨3,6,4,10279968525107⟩,⟨11,3,8,10279968524689⟩,⟨27,17,3,10279968523547⟩,⟨2,25,7,10279968449929⟩,⟨3,11,6,10279968524971⟩,⟨11,15,2,10279968524521⟩,⟨27,9,11,10279968517193⟩]
private theorem at3206239 : Packed 3206239 :=
  packed_of_table table3206239 (by decide +kernel) ⟨p10279968521111,p10279968525107,p10279968524689,p10279968523547,p10279968449929,p10279968524971,p10279968524521,p10279968517193,True.intro⟩ (by decide +kernel)

theorem span3206239 {m : ℕ} (lo : 3206239 ≤ m) (hi : m < 3206243) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206239
  · simpa only [same] using at3206239
  · exact False.elim (no_prime_in_gap (start:=3206240) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206243 : List Entry := [⟨2,2,4,10279994175041⟩,⟨3,19,3,10279994170867⟩,⟨11,4,9,10279994173901⟩,⟨27,5,6,10279994175007⟩,⟨2,7,7,10279994174869⟩,⟨3,3,11,10279994167129⟩,⟨11,18,5,10279994172451⟩,⟨27,6,8,10279994174627⟩]
private theorem at3206243 : Packed 3206243 :=
  packed_of_table table3206243 (by decide +kernel) ⟨p10279994175041,p10279994170867,p10279994173901,p10279994175007,p10279994174869,p10279994167129,p10279994172451,p10279994174627,True.intro⟩ (by decide +kernel)

theorem span3206243 {m : ℕ} (lo : 3206243 ≤ m) (hi : m < 3206249) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206243
  · simpa only [same] using at3206243
  · exact False.elim (no_prime_in_gap (start:=3206244) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206249 : List Entry := [⟨2,14,4,10280032649617⟩,⟨3,7,3,10280032649987⟩,⟨11,15,2,10280032649401⟩,⟨27,5,9,10280032648867⟩,⟨2,2,10,10280032646977⟩,⟨3,9,7,10280032649801⟩,⟨11,18,8,10280032646987⟩,⟨27,17,6,10280032648367⟩]
private theorem at3206249 : Packed 3206249 :=
  packed_of_table table3206249 (by decide +kernel) ⟨p10280032649617,p10280032649987,p10280032649401,p10280032648867,p10280032646977,p10280032649801,p10280032646987,p10280032648367,True.intro⟩ (by decide +kernel)

theorem span3206249 {m : ℕ} (lo : 3206249 ≤ m) (hi : m < 3206257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206249
  · simpa only [same] using at3206249
  · exact False.elim (no_prime_in_gap (start:=3206250) (ds:=[2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206257 : List Entry := [⟨2,11,4,10280083949953⟩,⟨3,6,10,10280083947019⟩,⟨11,9,7,10280083949857⟩,⟨27,5,6,10280083950007⟩,⟨2,16,5,10280083949039⟩,⟨3,15,11,10280083941521⟩,⟨11,17,9,10280083947307⟩,⟨27,18,2,10280083947491⟩]
private theorem at3206257 : Packed 3206257 :=
  packed_of_table table3206257 (by decide +kernel) ⟨p10280083949953,p10280083947019,p10280083949857,p10280083950007,p10280083949039,p10280083941521,p10280083947307,p10280083947491,True.intro⟩ (by decide +kernel)

theorem span3206257 {m : ℕ} (lo : 3206257 ≤ m) (hi : m < 3206261) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206257
  · simpa only [same] using at3206257
  · exact False.elim (no_prime_in_gap (start:=3206258) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206261 : List Entry := [⟨2,2,4,10280109600113⟩,⟨3,6,5,10280109600091⟩,⟨11,9,2,10280109600097⟩,⟨27,10,6,10280109600029⟩,⟨2,4,11,10280109592199⟩,⟨3,17,3,10280109598523⟩,⟨11,7,9,10280109598963⟩,⟨27,15,7,10280109599369⟩]
private theorem at3206261 : Packed 3206261 :=
  packed_of_table table3206261 (by decide +kernel) ⟨p10280109600113,p10280109600091,p10280109600097,p10280109600029,p10280109592199,p10280109598523,p10280109598963,p10280109599369,True.intro⟩ (by decide +kernel)

theorem span3206261 {m : ℕ} (lo : 3206261 ≤ m) (hi : m < 3206267) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206261
  · simpa only [same] using at3206261
  · exact False.elim (no_prime_in_gap (start:=3206262) (ds:=[2,349,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206267 : List Entry := [⟨2,4,2,10280148075287⟩,⟨3,10,6,10280148075173⟩,⟨11,15,4,10280148074681⟩,⟨27,13,9,10280148073927⟩,⟨2,7,10,10280148072253⟩,⟨3,3,7,10280148075121⟩,⟨11,23,3,10280148046639⟩,⟨27,9,11,10280148067361⟩]
private theorem at3206267 : Packed 3206267 :=
  packed_of_table table3206267 (by decide +kernel) ⟨p10280148075287,p10280148075173,p10280148074681,p10280148073927,p10280148072253,p10280148075121,p10280148046639,p10280148067361,True.intro⟩ (by decide +kernel)

theorem span3206267 {m : ℕ} (lo : 3206267 ≤ m) (hi : m < 3206297) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206267
  · simpa only [same] using at3206267
  · exact False.elim (no_prime_in_gap (start:=3206268) (ds:=[2,11,2,3,2,7,2,5,2,3,2,827,2,13,2,3,2,5,2,7,2,3,2,11,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206297 : List Entry := [⟨2,11,4,10280340452113⟩,⟨3,9,2,10280340452177⟩,⟨11,12,5,10280340452051⟩,⟨27,7,6,10280340452159⟩,⟨2,17,10,10280340447589⟩,⟨3,3,11,10280340444289⟩,⟨11,2,9,10280340451063⟩,⟨27,13,3,10280340451999⟩]
private theorem at3206297 : Packed 3206297 :=
  packed_of_table table3206297 (by decide +kernel) ⟨p10280340452113,p10280340452177,p10280340452051,p10280340452159,p10280340447589,p10280340444289,p10280340451063,p10280340451999,True.intro⟩ (by decide +kernel)

theorem span3206297 {m : ℕ} (lo : 3206297 ≤ m) (hi : m < 3206303) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206297
  · simpa only [same] using at3206297
  · exact False.elim (no_prime_in_gap (start:=3206298) (ds:=[2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206303 : List Entry := [⟨2,2,4,10280378927801⟩,⟨3,15,5,10280378927177⟩,⟨11,10,3,10280378927761⟩,⟨27,9,7,10280378927633⟩,⟨2,8,2,10280378927789⟩,⟨3,3,14,10280378785681⟩,⟨11,21,8,10280378916433⟩,⟨27,18,10,10280378922227⟩]
private theorem at3206303 : Packed 3206303 :=
  packed_of_table table3206303 (by decide +kernel) ⟨p10280378927801,p10280378927177,p10280378927761,p10280378927633,p10280378927789,p10280378785681,p10280378916433,p10280378922227,True.intro⟩ (by decide +kernel)

theorem span3206303 {m : ℕ} (lo : 3206303 ≤ m) (hi : m < 3206311) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206303
  · simpa only [same] using at3206303
  · exact False.elim (no_prime_in_gap (start:=3206304) (ds:=[2,5,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
