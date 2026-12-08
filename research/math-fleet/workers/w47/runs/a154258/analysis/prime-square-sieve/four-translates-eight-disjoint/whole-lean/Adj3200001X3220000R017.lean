import AdjacentEightKernel
import Adj3200001X3220000P218
import Adj3200001X3220000P219

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202271 : List Entry := [⟨2,10,2,10254539557387⟩,⟨3,6,5,10254539557411⟩,⟨11,12,7,10254539557139⟩,⟨27,17,6,10254539555807⟩,⟨2,7,13,10254539503141⟩,⟨3,26,3,10254539436047⟩,⟨11,4,9,10254539556293⟩,⟨27,20,12,10254539529967⟩]
private theorem at3202271 : Packed 3202271 :=
  packed_of_table table3202271 (by decide +kernel) ⟨p10254539557387,p10254539557411,p10254539557139,p10254539555807,p10254539503141,p10254539436047,p10254539556293,p10254539529967,True.intro⟩ (by decide +kernel)

theorem span3202271 {m : ℕ} (lo : 3202271 ≤ m) (hi : m < 3202301) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202271
  · simpa only [same] using at3202271
  · exact False.elim (no_prime_in_gap (start:=3202272) (ds:=[2,17,2,3,2,13,2,19,2,3,2,7,2,5,2,3,2,227,2,73,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202301 : List Entry := [⟨2,10,4,10254731694539⟩,⟨3,7,3,10254731694587⟩,⟨11,15,2,10254731694001⟩,⟨27,14,6,10254731694187⟩,⟨2,8,7,10254731694413⟩,⟨3,11,9,10254731693359⟩,⟨11,17,12,10254731672279⟩,⟨27,3,10,10254731691601⟩]
private theorem at3202301 : Packed 3202301 :=
  packed_of_table table3202301 (by decide +kernel) ⟨p10254731694539,p10254731694587,p10254731694001,p10254731694187,p10254731694413,p10254731693359,p10254731672279,p10254731691601,True.intro⟩ (by decide +kernel)

theorem span3202301 {m : ℕ} (lo : 3202301 ≤ m) (hi : m < 3202319) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202301
  · simpa only [same] using at3202301
  · exact False.elim (no_prime_in_gap (start:=3202302) (ds:=[2,13,2,3,2,17,2,11,2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202319 : List Entry := [⟨2,11,8,10254846977233⟩,⟨3,6,4,10254846977747⟩,⟨11,18,10,10254846972163⟩,⟨27,2,6,10254846977723⟩,⟨2,8,11,10254846969821⟩,⟨3,10,9,10254846976553⟩,⟨11,5,12,10254846957031⟩,⟨27,19,3,10254846973603⟩]
private theorem at3202319 : Packed 3202319 :=
  packed_of_table table3202319 (by decide +kernel) ⟨p10254846977233,p10254846977747,p10254846972163,p10254846977723,p10254846969821,p10254846976553,p10254846957031,p10254846973603,True.intro⟩ (by decide +kernel)

theorem span3202319 {m : ℕ} (lo : 3202319 ≤ m) (hi : m < 3202321) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202319
  · simpa only [same] using at3202319
  · exact False.elim (no_prime_in_gap (start:=3202320) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202321 : List Entry := [⟨2,14,4,10254859786657⟩,⟨3,9,2,10254859787009⟩,⟨11,10,3,10254859786993⟩,⟨27,7,6,10254859786991⟩,⟨2,17,5,10254859785421⟩,⟨3,6,10,10254859784011⟩,⟨11,15,7,10254859786273⟩,⟨27,11,9,10254859785823⟩]
private theorem at3202321 : Packed 3202321 :=
  packed_of_table table3202321 (by decide +kernel) ⟨p10254859786657,p10254859787009,p10254859786993,p10254859786991,p10254859785421,p10254859784011,p10254859786273,p10254859785823,True.intro⟩ (by decide +kernel)

theorem span3202321 {m : ℕ} (lo : 3202321 ≤ m) (hi : m < 3202327) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202321
  · simpa only [same] using at3202321
  · exact False.elim (no_prime_in_gap (start:=3202322) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3202327 : List Entry := [⟨2,2,4,10254898214921⟩,⟨3,3,7,10254898214761⟩,⟨11,18,5,10254898212331⟩,⟨27,7,9,10254898213787⟩,⟨2,11,8,10254898214401⟩,⟨3,15,2,10254898214321⟩,⟨11,12,10,10254898211771⟩,⟨27,6,11,10254898207027⟩]
private theorem at3202327 : Packed 3202327 :=
  packed_of_table table3202327 (by decide +kernel) ⟨p10254898214921,p10254898214761,p10254898212331,p10254898213787,p10254898214401,p10254898214321,p10254898211771,p10254898207027,True.intro⟩ (by decide +kernel)

theorem span3202327 {m : ℕ} (lo : 3202327 ≤ m) (hi : m < 3202333) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202327
  · simpa only [same] using at3202327
  · exact False.elim (no_prime_in_gap (start:=3202328) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3202333 : List Entry := [⟨2,10,4,10254936642827⟩,⟨3,11,6,10254936642739⟩,⟨11,16,3,10254936641909⟩,⟨27,18,5,10254936640307⟩,⟨2,13,8,10254936642217⟩,⟨3,3,7,10254936642721⟩,⟨11,2,9,10254936641743⟩,⟨27,15,10,10254936639281⟩]
private theorem at3202333 : Packed 3202333 :=
  packed_of_table table3202333 (by decide +kernel) ⟨p10254936642827,p10254936642739,p10254936641909,p10254936640307,p10254936642217,p10254936642721,p10254936641743,p10254936639281,True.intro⟩ (by decide +kernel)

theorem span3202333 {m : ℕ} (lo : 3202333 ≤ m) (hi : m < 3202337) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202333
  · simpa only [same] using at3202333
  · exact False.elim (no_prime_in_gap (start:=3202334) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202337 : List Entry := [⟨2,10,4,10254962261507⟩,⟨3,6,5,10254962261539⟩,⟨11,4,6,10254962261513⟩,⟨27,11,3,10254962261503⟩,⟨2,17,8,10254962259533⟩,⟨3,3,11,10254962253649⟩,⟨11,15,7,10254962260801⟩,⟨27,7,9,10254962260427⟩]
private theorem at3202337 : Packed 3202337 :=
  packed_of_table table3202337 (by decide +kernel) ⟨p10254962261507,p10254962261539,p10254962261513,p10254962261503,p10254962259533,p10254962253649,p10254962260801,p10254962260427,True.intro⟩ (by decide +kernel)

theorem span3202337 {m : ℕ} (lo : 3202337 ≤ m) (hi : m < 3202349) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202337
  · simpa only [same] using at3202337
  · exact False.elim (no_prime_in_gap (start:=3202338) (ds:=[2,7,2,3,2,59,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202349 : List Entry := [⟨2,7,4,10255039117781⟩,⟨3,6,7,10255039117627⟩,⟨11,16,9,10255039115669⟩,⟨27,10,6,10255039117709⟩,⟨2,2,8,10255039117361⟩,⟨3,17,15,10255038744107⟩,⟨11,18,10,10255039112203⟩,⟨27,15,2,10255039117217⟩]
private theorem at3202349 : Packed 3202349 :=
  packed_of_table table3202349 (by decide +kernel) ⟨p10255039117781,p10255039117627,p10255039115669,p10255039117709,p10255039117361,p10255038744107,p10255039112203,p10255039117217,True.intro⟩ (by decide +kernel)

theorem span3202349 {m : ℕ} (lo : 3202349 ≤ m) (hi : m < 3202351) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202349
  · simpa only [same] using at3202349
  · exact False.elim (no_prime_in_gap (start:=3202350) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202351 : List Entry := [⟨2,4,2,10255051927199⟩,⟨3,6,5,10255051927171⟩,⟨11,9,8,10255051926737⟩,⟨27,14,6,10255051926787⟩,⟨2,8,7,10255051927013⟩,⟨3,12,4,10255051927051⟩,⟨11,18,10,10255051921603⟩,⟨27,7,9,10255051926059⟩]
private theorem at3202351 : Packed 3202351 :=
  packed_of_table table3202351 (by decide +kernel) ⟨p10255051927199,p10255051927171,p10255051926737,p10255051926787,p10255051927013,p10255051927051,p10255051921603,p10255051926059,True.intro⟩ (by decide +kernel)

theorem span3202351 {m : ℕ} (lo : 3202351 ≤ m) (hi : m < 3202363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202351
  · simpa only [same] using at3202351
  · exact False.elim (no_prime_in_gap (start:=3202352) (ds:=[2,3,2,5,2,1451,2,3,2,239,2]) (by decide +kernel) (by omega) hi prime)

private def table3202363 : List Entry := [⟨2,7,4,10255128783749⟩,⟨3,14,3,10255128783391⟩,⟨11,18,5,10255128781171⟩,⟨27,10,6,10255128783677⟩,⟨2,16,10,10255128779759⟩,⟨3,6,8,10255128783323⟩,⟨11,5,12,10255128763039⟩,⟨27,13,9,10255128782407⟩]
private theorem at3202363 : Packed 3202363 :=
  packed_of_table table3202363 (by decide +kernel) ⟨p10255128783749,p10255128783391,p10255128781171,p10255128783677,p10255128779759,p10255128783323,p10255128763039,p10255128782407,True.intro⟩ (by decide +kernel)

theorem span3202363 {m : ℕ} (lo : 3202363 ≤ m) (hi : m < 3202369) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202363
  · simpa only [same] using at3202363
  · exact False.elim (no_prime_in_gap (start:=3202364) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
