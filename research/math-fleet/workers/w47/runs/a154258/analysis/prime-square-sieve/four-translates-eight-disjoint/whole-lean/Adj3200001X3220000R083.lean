import AdjacentEightKernel
import Adj3200001X3220000P273
import Adj3200001X3220000P274

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211979 : List Entry := [⟨2,7,4,10316809096421⟩,⟨3,5,9,10316809095283⟩,⟨11,8,6,10316809096367⟩,⟨27,18,5,10316809093859⟩,⟨2,26,7,10316808974881⟩,⟨3,6,10,10316809093411⟩,⟨11,20,3,10316809089683⟩,⟨27,21,2,10316809085521⟩]
private theorem at3211979 : Packed 3211979 :=
  packed_of_table table3211979 (by decide +kernel) ⟨p10316809096421,p10316809095283,p10316809096367,p10316809093859,p10316808974881,p10316809093411,p10316809089683,p10316809085521,True.intro⟩ (by decide +kernel)

theorem span3211979 {m : ℕ} (lo : 3211979 ≤ m) (hi : m < 3211987) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211979
  · simpa only [same] using at3211979
  · exact False.elim (no_prime_in_gap (start:=3211980) (ds:=[2,41,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211987 : List Entry := [⟨2,13,8,10316860487497⟩,⟨3,5,3,10316860488163⟩,⟨11,12,7,10316860487867⟩,⟨27,7,6,10316860488119⟩,⟨2,4,11,10316860480247⟩,⟨3,16,12,10316860466449⟩,⟨11,18,5,10316860485571⟩,⟨27,6,10,10316860485163⟩]
private theorem at3211987 : Packed 3211987 :=
  packed_of_table table3211987 (by decide +kernel) ⟨p10316860487497,p10316860488163,p10316860487867,p10316860488119,p10316860480247,p10316860466449,p10316860485571,p10316860485163,True.intro⟩ (by decide +kernel)

theorem span3211987 {m : ℕ} (lo : 3211987 ≤ m) (hi : m < 3212009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211987
  · simpa only [same] using at3211987
  · exact False.elim (no_prime_in_gap (start:=3211988) (ds:=[2,3,2,619,2,149,2,3,2,17,2,7,2,3,2,31,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212009 : List Entry := [⟨2,11,8,10317001815553⟩,⟨3,6,4,10317001816067⟩,⟨11,12,7,10317001815779⟩,⟨27,7,9,10317001814939⟩,⟨2,20,13,10317001755029⟩,⟨3,17,6,10317001814423⟩,⟨11,15,2,10317001815481⟩,⟨27,19,3,10317001811923⟩]
private theorem at3212009 : Packed 3212009 :=
  packed_of_table table3212009 (by decide +kernel) ⟨p10317001815553,p10317001816067,p10317001815779,p10317001814939,p10317001755029,p10317001814423,p10317001815481,p10317001811923,True.intro⟩ (by decide +kernel)

theorem span3212009 {m : ℕ} (lo : 3212009 ≤ m) (hi : m < 3212021) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212009
  · simpa only [same] using at3212009
  · exact False.elim (no_prime_in_gap (start:=3212010) (ds:=[2,11,2,3,2,5,2,83,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212021 : List Entry := [⟨2,5,8,10317078903997⟩,⟨3,6,5,10317078904411⟩,⟨11,2,6,10317078904387⟩,⟨27,14,3,10317078904087⟩,⟨2,23,4,10317078875777⟩,⟨3,10,9,10317078903233⟩,⟨11,24,11,10317078850163⟩,⟨27,15,7,10317078903689⟩]
private theorem at3212021 : Packed 3212021 :=
  packed_of_table table3212021 (by decide +kernel) ⟨p10317078903997,p10317078904411,p10317078904387,p10317078904087,p10317078875777,p10317078903233,p10317078850163,p10317078903689,True.intro⟩ (by decide +kernel)

theorem span3212021 {m : ℕ} (lo : 3212021 ≤ m) (hi : m < 3212023) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212021
  · simpa only [same] using at3212021
  · exact False.elim (no_prime_in_gap (start:=3212022) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3212023 : List Entry := [⟨2,4,5,10317091752503⟩,⟨3,3,7,10317091752361⟩,⟨11,17,3,10317091750939⟩,⟨27,7,6,10317091752479⟩,⟨2,10,10,10317091749451⟩,⟨3,12,8,10317091751947⟩,⟨11,15,11,10317091744009⟩,⟨27,18,2,10317091749971⟩]
private theorem at3212023 : Packed 3212023 :=
  packed_of_table table3212023 (by decide +kernel) ⟨p10317091752503,p10317091752361,p10317091750939,p10317091752479,p10317091749451,p10317091751947,p10317091744009,p10317091749971,True.intro⟩ (by decide +kernel)

theorem span3212023 {m : ℕ} (lo : 3212023 ≤ m) (hi : m < 3212029) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212023
  · simpa only [same] using at3212023
  · exact False.elim (no_prime_in_gap (start:=3212024) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3212029 : List Entry := [⟨2,5,4,10317130296829⟩,⟨3,11,9,10317130295599⟩,⟨11,3,8,10317130296409⟩,⟨27,14,6,10317130296427⟩,⟨2,17,5,10317130295221⟩,⟨3,19,3,10317130292659⟩,⟨11,15,2,10317130296241⟩,⟨27,8,12,10317130276111⟩]
private theorem at3212029 : Packed 3212029 :=
  packed_of_table table3212029 (by decide +kernel) ⟨p10317130296829,p10317130295599,p10317130296409,p10317130296427,p10317130295221,p10317130292659,p10317130296241,p10317130276111,True.intro⟩ (by decide +kernel)

theorem span3212029 {m : ℕ} (lo : 3212029 ≤ m) (hi : m < 3212039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212029
  · simpa only [same] using at3212029
  · exact False.elim (no_prime_in_gap (start:=3212030) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212039 : List Entry := [⟨2,11,8,10317194536993⟩,⟨3,15,5,10317194536889⟩,⟨11,10,6,10317194537413⟩,⟨27,18,10,10317194531939⟩,⟨2,16,13,10317194482247⟩,⟨3,24,4,10317194491147⟩,⟨11,26,15,10317194044039⟩,⟨27,20,12,10317194510047⟩]
private theorem at3212039 : Packed 3212039 :=
  packed_of_table table3212039 (by decide +kernel) ⟨p10317194536993,p10317194536889,p10317194537413,p10317194531939,p10317194482247,p10317194491147,p10317194044039,p10317194510047,True.intro⟩ (by decide +kernel)

theorem span3212039 {m : ℕ} (lo : 3212039 ≤ m) (hi : m < 3212071) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212039
  · simpa only [same] using at3212039
  · exact False.elim (no_prime_in_gap (start:=3212040) (ds:=[2,7,2,3,2,5,2,67,2,3,2,641,2,13,2,3,2,43,2,199,2,3,2,41,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3212071 : List Entry := [⟨2,7,4,10317400109021⟩,⟨3,12,8,10317400108459⟩,⟨11,9,5,10317400108993⟩,⟨27,17,3,10317400107467⟩,⟨2,4,7,10317400108871⟩,⟨3,6,10,10317400106011⟩,⟨11,10,9,10317400107841⟩,⟨27,18,2,10317400106483⟩]
private theorem at3212071 : Packed 3212071 :=
  packed_of_table table3212071 (by decide +kernel) ⟨p10317400109021,p10317400108459,p10317400108993,p10317400107467,p10317400108871,p10317400106011,p10317400107841,p10317400106483,True.intro⟩ (by decide +kernel)

theorem span3212071 {m : ℕ} (lo : 3212071 ≤ m) (hi : m < 3212087) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212071
  · simpa only [same] using at3212071
  · exact False.elim (no_prime_in_gap (start:=3212072) (ds:=[2,3,2,5,2,11,2,3,2,37,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212087 : List Entry := [⟨2,7,4,10317502895549⟩,⟨3,5,3,10317502895563⟩,⟨11,10,6,10317502895461⟩,⟨27,9,5,10317502895537⟩,⟨2,17,10,10317502890949⟩,⟨3,11,9,10317502894327⟩,⟨11,15,2,10317502894969⟩,⟨27,6,11,10317502887667⟩]
private theorem at3212087 : Packed 3212087 :=
  packed_of_table table3212087 (by decide +kernel) ⟨p10317502895549,p10317502895563,p10317502895461,p10317502895537,p10317502890949,p10317502894327,p10317502894969,p10317502887667,True.intro⟩ (by decide +kernel)

theorem span3212087 {m : ℕ} (lo : 3212087 ≤ m) (hi : m < 3212089) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212087
  · simpa only [same] using at3212087
  · exact False.elim (no_prime_in_gap (start:=3212088) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3212089 : List Entry := [⟨2,10,2,10317515743867⟩,⟨3,2,3,10317515743919⟩,⟨11,3,8,10317515743489⟩,⟨27,5,6,10317515743879⟩,⟨2,4,11,10317515735999⟩,⟨3,6,7,10317515743747⟩,⟨11,15,10,10317515740297⟩,⟨27,19,9,10317515738611⟩]
private theorem at3212089 : Packed 3212089 :=
  packed_of_table table3212089 (by decide +kernel) ⟨p10317515743867,p10317515743919,p10317515743489,p10317515743879,p10317515735999,p10317515743747,p10317515740297,p10317515738611,True.intro⟩ (by decide +kernel)

theorem span3212089 {m : ℕ} (lo : 3212089 ≤ m) (hi : m < 3212093) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212089
  · simpa only [same] using at3212089
  · exact False.elim (no_prime_in_gap (start:=3212090) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
