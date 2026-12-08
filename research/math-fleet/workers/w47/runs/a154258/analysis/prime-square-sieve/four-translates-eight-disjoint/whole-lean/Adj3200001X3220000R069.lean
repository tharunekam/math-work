import AdjacentEightKernel
import Adj3200001X3220000P261
import Adj3200001X3220000P262

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210043 : List Entry := [⟨2,7,7,10304376061669⟩,⟨3,6,8,10304376061403⟩,⟨11,9,5,10304376061801⟩,⟨27,18,10,10304376056267⟩,⟨2,16,2,10304376060863⟩,⟨3,17,6,10304376060191⟩,⟨11,8,9,10304376060683⟩,⟨27,4,12,10304376041137⟩]
private theorem at3210043 : Packed 3210043 :=
  packed_of_table table3210043 (by decide +kernel) ⟨p10304376061669,p10304376061403,p10304376061801,p10304376056267,p10304376060863,p10304376060191,p10304376060683,p10304376041137,True.intro⟩ (by decide +kernel)

theorem span3210043 {m : ℕ} (lo : 3210043 ≤ m) (hi : m < 3210049) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210043
  · simpa only [same] using at3210043
  · exact False.elim (no_prime_in_gap (start:=3210044) (ds:=[2,3,2,137,2]) (by decide +kernel) (by omega) hi prime)

private def table3210049 : List Entry := [⟨2,8,10,10304414579357⟩,⟨3,10,9,10304414581193⟩,⟨11,18,5,10304414579803⟩,⟨27,14,6,10304414581987⟩,⟨2,26,8,10304414460569⟩,⟨3,21,11,10304414563537⟩,⟨11,25,3,10304414507383⟩,⟨27,4,12,10304414561689⟩]
private theorem at3210049 : Packed 3210049 :=
  packed_of_table table3210049 (by decide +kernel) ⟨p10304414579357,p10304414581193,p10304414579803,p10304414581987,p10304414460569,p10304414563537,p10304414507383,p10304414561689,True.intro⟩ (by decide +kernel)

theorem span3210049 {m : ℕ} (lo : 3210049 ≤ m) (hi : m < 3210061) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210049
  · simpa only [same] using at3210049
  · exact False.elim (no_prime_in_gap (start:=3210050) (ds:=[2,3,2,7,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3210061 : List Entry := [⟨2,10,2,10304491623667⟩,⟨3,6,4,10304491623707⟩,⟨11,3,8,10304491623289⟩,⟨27,15,5,10304491623113⟩,⟨2,2,11,10304491615801⟩,⟨3,13,3,10304491623487⟩,⟨11,7,9,10304491622563⟩,⟨27,18,10,10304491618139⟩]
private theorem at3210061 : Packed 3210061 :=
  packed_of_table table3210061 (by decide +kernel) ⟨p10304491623667,p10304491623707,p10304491623289,p10304491623113,p10304491615801,p10304491623487,p10304491622563,p10304491618139,True.intro⟩ (by decide +kernel)

theorem span3210061 {m : ℕ} (lo : 3210061 ≤ m) (hi : m < 3210073) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210061
  · simpa only [same] using at3210061
  · exact False.elim (no_prime_in_gap (start:=3210062) (ds:=[2,3,2,5,2,7,2,3,2,1627,2]) (by decide +kernel) (by omega) hi prime)

private def table3210073 : List Entry := [⟨2,10,7,10304568665107⟩,⟨3,5,3,10304568665323⟩,⟨11,7,9,10304568664171⟩,⟨27,3,8,10304568664913⟩,⟨2,13,4,10304568665089⟩,⟨3,2,6,10304568665267⟩,⟨11,18,10,10304568659731⟩,⟨27,22,12,10304568626909⟩]
private theorem at3210073 : Packed 3210073 :=
  packed_of_table table3210073 (by decide +kernel) ⟨p10304568665107,p10304568665323,p10304568664171,p10304568664913,p10304568665089,p10304568665267,p10304568659731,p10304568626909,True.intro⟩ (by decide +kernel)

theorem span3210073 {m : ℕ} (lo : 3210073 ≤ m) (hi : m < 3210089) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210073
  · simpa only [same] using at3210073
  · exact False.elim (no_prime_in_gap (start:=3210074) (ds:=[2,3,2,13,2,43,2,3,2,37,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210089 : List Entry := [⟨2,10,8,10304671387427⟩,⟨3,9,2,10304671387889⟩,⟨11,16,3,10304671386941⟩,⟨27,2,6,10304671387883⟩,⟨2,17,10,10304671383301⟩,⟨3,12,4,10304671387771⟩,⟨11,4,9,10304671386773⟩,⟨27,18,5,10304671385339⟩]
private theorem at3210089 : Packed 3210089 :=
  packed_of_table table3210089 (by decide +kernel) ⟨p10304671387427,p10304671387889,p10304671386941,p10304671387883,p10304671383301,p10304671387771,p10304671386773,p10304671385339,True.intro⟩ (by decide +kernel)

theorem span3210089 {m : ℕ} (lo : 3210089 ≤ m) (hi : m < 3210091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210089
  · simpa only [same] using at3210089
  · exact False.elim (no_prime_in_gap (start:=3210090) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3210091 : List Entry := [⟨2,10,2,10304684228227⟩,⟨3,14,9,10304684226751⟩,⟨11,9,7,10304684228089⟩,⟨27,8,12,10304684207551⟩,⟨2,5,8,10304684227837⟩,⟨3,17,6,10304684226623⟩,⟨11,24,11,10304684174003⟩,⟨27,15,13,10304684173409⟩]
private theorem at3210091 : Packed 3210091 :=
  packed_of_table table3210091 (by decide +kernel) ⟨p10304684228227,p10304684226751,p10304684228089,p10304684207551,p10304684227837,p10304684226623,p10304684174003,p10304684173409,True.intro⟩ (by decide +kernel)

theorem span3210091 {m : ℕ} (lo : 3210091 ≤ m) (hi : m < 3210101) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210091
  · simpa only [same] using at3210091
  · exact False.elim (no_prime_in_gap (start:=3210092) (ds:=[2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210101 : List Entry := [⟨2,7,4,10304748430181⟩,⟨3,6,7,10304748430027⟩,⟨11,18,10,10304748424603⟩,⟨27,10,3,10304748430169⟩,⟨2,8,5,10304748430157⟩,⟨3,17,6,10304748428543⟩,⟨11,25,12,10304748334451⟩,⟨27,15,2,10304748429617⟩]
private theorem at3210101 : Packed 3210101 :=
  packed_of_table table3210101 (by decide +kernel) ⟨p10304748430181,p10304748430027,p10304748424603,p10304748430169,p10304748430157,p10304748428543,p10304748334451,p10304748429617,True.intro⟩ (by decide +kernel)

theorem span3210101 {m : ℕ} (lo : 3210101 ≤ m) (hi : m < 3210113) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210101
  · simpa only [same] using at3210101
  · exact False.elim (no_prime_in_gap (start:=3210102) (ds:=[2,13,2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210113 : List Entry := [⟨2,2,4,10304825472761⟩,⟨3,11,3,10304825472679⟩,⟨11,12,5,10304825472611⟩,⟨27,5,6,10304825472727⟩,⟨2,23,2,10304825444113⟩,⟨3,9,7,10304825472569⟩,⟨11,15,8,10304825471729⟩,⟨27,19,9,10304825467459⟩]
private theorem at3210113 : Packed 3210113 :=
  packed_of_table table3210113 (by decide +kernel) ⟨p10304825472761,p10304825472679,p10304825472611,p10304825472727,p10304825444113,p10304825472569,p10304825471729,p10304825467459,True.intro⟩ (by decide +kernel)

theorem span3210113 {m : ℕ} (lo : 3210113 ≤ m) (hi : m < 3210121) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210113
  · simpa only [same] using at3210113
  · exact False.elim (no_prime_in_gap (start:=3210114) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3210121 : List Entry := [⟨2,2,4,10304876834633⟩,⟨3,15,10,10304876831009⟩,⟨11,10,9,10304876833441⟩,⟨27,5,6,10304876834599⟩,⟨2,8,7,10304876834453⟩,⟨3,3,11,10304876826721⟩,⟨11,9,13,10304876780329⟩,⟨27,13,3,10304876834431⟩]
private theorem at3210121 : Packed 3210121 :=
  packed_of_table table3210121 (by decide +kernel) ⟨p10304876834633,p10304876831009,p10304876833441,p10304876834599,p10304876834453,p10304876826721,p10304876780329,p10304876834431,True.intro⟩ (by decide +kernel)

theorem span3210121 {m : ℕ} (lo : 3210121 ≤ m) (hi : m < 3210167) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210121
  · simpa only [same] using at3210121
  · exact False.elim (no_prime_in_gap (start:=3210122) (ds:=[2,3,2,5,2,17,2,3,2,59,2,23,2,3,2,7,2,1151,2,3,2,31,2,5,2,3,2,367,2,7,2,3,2,5,2,37,2,3,2,17,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210167 : List Entry := [⟨2,2,4,10305172167881⟩,⟨3,3,7,10305172167721⟩,⟨11,16,3,10305172166909⟩,⟨27,6,11,10305172159987⟩,⟨2,7,2,10305172167877⟩,⟨3,14,12,10305172146779⟩,⟨11,4,9,10305172166741⟩,⟨27,21,8,10305172156529⟩]
private theorem at3210167 : Packed 3210167 :=
  packed_of_table table3210167 (by decide +kernel) ⟨p10305172167881,p10305172167721,p10305172166909,p10305172159987,p10305172167877,p10305172146779,p10305172166741,p10305172156529,True.intro⟩ (by decide +kernel)

theorem span3210167 {m : ℕ} (lo : 3210167 ≤ m) (hi : m < 3210199) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210167
  · simpa only [same] using at3210167
  · exact False.elim (no_prime_in_gap (start:=3210168) (ds:=[2,193,2,3,2,787,2,5,2,3,2,7,2,13,2,3,2,5,2,257,2,3,2,83,2,7,2,3,2,1013,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
