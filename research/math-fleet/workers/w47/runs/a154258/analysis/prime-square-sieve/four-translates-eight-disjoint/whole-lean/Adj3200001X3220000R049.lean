import AdjacentEightKernel
import Adj3200001X3220000P245

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207119 : List Entry := [⟨2,5,4,10285612280149⟩,⟨3,7,3,10285612280147⟩,⟨11,9,5,10285612280113⟩,⟨27,12,8,10285612279603⟩,⟨2,10,2,10285612280107⟩,⟨3,6,10,10285612277131⟩,⟨11,8,6,10285612280087⟩,⟨27,15,7,10285612279409⟩]
private theorem at3207119 : Packed 3207119 :=
  packed_of_table table3207119 (by decide +kernel) ⟨p10285612280149,p10285612280147,p10285612280113,p10285612279603,p10285612280107,p10285612277131,p10285612280087,p10285612279409,True.intro⟩ (by decide +kernel)

theorem span3207119 {m : ℕ} (lo : 3207119 ≤ m) (hi : m < 3207121) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207119
  · simpa only [same] using at3207119
  · exact False.elim (no_prime_in_gap (start:=3207120) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207121 : List Entry := [⟨2,8,2,10285625108621⟩,⟨3,6,5,10285625108611⟩,⟨11,10,6,10285625108533⟩,⟨27,17,3,10285625107067⟩,⟨2,13,4,10285625108401⟩,⟨3,2,9,10285625107487⟩,⟨11,9,7,10285625108449⟩,⟨27,3,10,10285625105641⟩]
private theorem at3207121 : Packed 3207121 :=
  packed_of_table table3207121 (by decide +kernel) ⟨p10285625108621,p10285625108611,p10285625108533,p10285625107067,p10285625108401,p10285625107487,p10285625108449,p10285625105641,True.intro⟩ (by decide +kernel)

theorem span3207121 {m : ℕ} (lo : 3207121 ≤ m) (hi : m < 3207133) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207121
  · simpa only [same] using at3207121
  · exact False.elim (no_prime_in_gap (start:=3207122) (ds:=[2,3,2,5,2,7,2,3,2,127,2]) (by decide +kernel) (by omega) hi prime)

private def table3207133 : List Entry := [⟨2,8,7,10285702079501⟩,⟨3,5,6,10285702079623⟩,⟨11,9,5,10285702079641⟩,⟨27,12,4,10285702079563⟩,⟨2,7,10,10285702076653⟩,⟨3,10,9,10285702078481⟩,⟨11,15,8,10285702078649⟩,⟨27,6,11,10285702071787⟩]
private theorem at3207133 : Packed 3207133 :=
  packed_of_table table3207133 (by decide +kernel) ⟨p10285702079501,p10285702079623,p10285702079641,p10285702079563,p10285702076653,p10285702078481,p10285702078649,p10285702071787,True.intro⟩ (by decide +kernel)

theorem span3207133 {m : ℕ} (lo : 3207133 ≤ m) (hi : m < 3207137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207133
  · simpa only [same] using at3207133
  · exact False.elim (no_prime_in_gap (start:=3207134) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207137 : List Entry := [⟨2,2,4,10285727736761⟩,⟨3,5,3,10285727736763⟩,⟨11,15,2,10285727736169⟩,⟨27,10,6,10285727736677⟩,⟨2,7,10,10285727733733⟩,⟨3,21,7,10285727725657⟩,⟨11,8,9,10285727735603⟩,⟨27,12,8,10285727736211⟩]
private theorem at3207137 : Packed 3207137 :=
  packed_of_table table3207137 (by decide +kernel) ⟨p10285727736761,p10285727736763,p10285727736169,p10285727736677,p10285727733733,p10285727725657,p10285727735603,p10285727736211,True.intro⟩ (by decide +kernel)

theorem span3207137 {m : ℕ} (lo : 3207137 ≤ m) (hi : m < 3207151) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207137
  · simpa only [same] using at3207137
  · exact False.elim (no_prime_in_gap (start:=3207138) (ds:=[2,13,2,3,2,19,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3207151 : List Entry := [⟨2,19,8,10285817532181⟩,⟨3,3,5,10285817536777⟩,⟨11,9,4,10285817536769⟩,⟨27,2,6,10285817536763⟩,⟨2,7,11,10285817528869⟩,⟨3,18,7,10285817534051⟩,⟨11,16,9,10285817534669⟩,⟨27,15,10,10285817533193⟩]
private theorem at3207151 : Packed 3207151 :=
  packed_of_table table3207151 (by decide +kernel) ⟨p10285817532181,p10285817536777,p10285817536769,p10285817536763,p10285817528869,p10285817534051,p10285817534669,p10285817533193,True.intro⟩ (by decide +kernel)

theorem span3207151 {m : ℕ} (lo : 3207151 ≤ m) (hi : m < 3207157) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207151
  · simpa only [same] using at3207151
  · exact False.elim (no_prime_in_gap (start:=3207152) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207157 : List Entry := [⟨2,8,7,10285856022461⟩,⟨3,5,9,10285856021491⟩,⟨11,10,3,10285856022601⟩,⟨27,7,6,10285856022599⟩,⟨2,16,2,10285856021663⟩,⟨3,6,10,10285856019619⟩,⟨11,18,5,10285856020051⟩,⟨27,27,4,10285855826249⟩]
private theorem at3207157 : Packed 3207157 :=
  packed_of_table table3207157 (by decide +kernel) ⟨p10285856022461,p10285856021491,p10285856022601,p10285856022599,p10285856021663,p10285856019619,p10285856020051,p10285855826249,True.intro⟩ (by decide +kernel)

theorem span3207157 {m : ℕ} (lo : 3207157 ≤ m) (hi : m < 3207161) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207157
  · simpa only [same] using at3207157
  · exact False.elim (no_prime_in_gap (start:=3207158) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207161 : List Entry := [⟨2,2,5,10285881679897⟩,⟨3,5,9,10285881678763⟩,⟨11,8,6,10285881679847⟩,⟨27,18,11,10285881669443⟩,⟨2,4,7,10285881679751⟩,⟨3,3,10,10285881676897⟩,⟨11,9,8,10285881679457⟩,⟨27,21,14,10285881526873⟩]
private theorem at3207161 : Packed 3207161 :=
  packed_of_table table3207161 (by decide +kernel) ⟨p10285881679897,p10285881678763,p10285881679847,p10285881669443,p10285881679751,p10285881676897,p10285881679457,p10285881526873,True.intro⟩ (by decide +kernel)

theorem span3207161 {m : ℕ} (lo : 3207161 ≤ m) (hi : m < 3207173) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207161
  · simpa only [same] using at3207161
  · exact False.elim (no_prime_in_gap (start:=3207162) (ds:=[2,79,2,3,2,31,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207173 : List Entry := [⟨2,7,8,10285958651477⟩,⟨3,9,7,10285958651729⟩,⟨11,15,4,10285958651321⟩,⟨27,18,2,10285958649371⟩,⟨2,2,11,10285958644009⟩,⟨3,5,9,10285958650771⟩,⟨11,20,6,10285958645111⟩,⟨27,3,10,10285958648929⟩]
private theorem at3207173 : Packed 3207173 :=
  packed_of_table table3207173 (by decide +kernel) ⟨p10285958651477,p10285958651729,p10285958651321,p10285958649371,p10285958644009,p10285958650771,p10285958645111,p10285958648929,True.intro⟩ (by decide +kernel)

theorem span3207173 {m : ℕ} (lo : 3207173 ≤ m) (hi : m < 3207187) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207173
  · simpa only [same] using at3207173
  · exact False.elim (no_prime_in_gap (start:=3207174) (ds:=[2,5,2,3,2,647,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207187 : List Entry := [⟨2,13,8,10286048452297⟩,⟨3,9,5,10286048452913⟩,⟨11,18,10,10286048447371⟩,⟨27,3,11,10286048445073⟩,⟨2,22,4,10286048435251⟩,⟨3,14,9,10286048451439⟩,⟨11,5,12,10286048432239⟩,⟨27,25,3,10286048377967⟩]
private theorem at3207187 : Packed 3207187 :=
  packed_of_table table3207187 (by decide +kernel) ⟨p10286048452297,p10286048452913,p10286048447371,p10286048445073,p10286048435251,p10286048451439,p10286048432239,p10286048377967,True.intro⟩ (by decide +kernel)

theorem span3207187 {m : ℕ} (lo : 3207187 ≤ m) (hi : m < 3207199) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207187
  · simpa only [same] using at3207187
  · exact False.elim (no_prime_in_gap (start:=3207188) (ds:=[2,3,2,13,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3207199 : List Entry := [⟨2,8,7,10286125425413⟩,⟨3,3,8,10286125425161⟩,⟨11,10,6,10286125425493⟩,⟨27,5,9,10286125424467⟩,⟨2,17,4,10286125423997⟩,⟨3,15,5,10286125424969⟩,⟨11,18,11,10286125415107⟩,⟨27,21,10,10286125411657⟩]
private theorem at3207199 : Packed 3207199 :=
  packed_of_table table3207199 (by decide +kernel) ⟨p10286125425413,p10286125425161,p10286125425493,p10286125424467,p10286125423997,p10286125424969,p10286125415107,p10286125411657,True.intro⟩ (by decide +kernel)

theorem span3207199 {m : ℕ} (lo : 3207199 ≤ m) (hi : m < 3207221) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207199
  · simpa only [same] using at3207199
  · exact False.elim (no_prime_in_gap (start:=3207200) (ds:=[2,3,2,17,2,5,2,3,2,509,2,7,2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
