import AdjacentEightKernel
import Adj3200001X3220000P300

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216691 : List Entry := [⟨2,7,4,10347100989461⟩,⟨3,6,5,10347100989451⟩,⟨11,2,6,10347100989427⟩,⟨27,5,12,10347100968767⟩,⟨2,11,8,10347100988953⟩,⟨3,17,9,10347100986731⟩,⟨11,20,3,10347100982723⟩,⟨27,21,13,10347100924273⟩]
private theorem at3216691 : Packed 3216691 :=
  packed_of_table table3216691 (by decide +kernel) ⟨p10347100989461,p10347100989451,p10347100989427,p10347100968767,p10347100988953,p10347100986731,p10347100982723,p10347100924273,True.intro⟩ (by decide +kernel)

theorem span3216691 {m : ℕ} (lo : 3216691 ≤ m) (hi : m < 3216751) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216691
  · simpa only [same] using at3216691
  · exact False.elim (no_prime_in_gap (start:=3216692) (ds:=[2,3,2,5,2,11,2,3,2,43,2,7,2,3,2,13,2,29,2,3,2,61,2,5,2,3,2,11,2,937,2,3,2,5,2,47,2,3,2,7,2,13,2,3,2,41,2,59,2,3,2,37,2,5,2,3,2,101,2]) (by decide +kernel) (by omega) hi prime)

private def table3216751 : List Entry := [⟨2,8,5,10347486995957⟩,⟨3,14,6,10347486995563⟩,⟨11,10,3,10347486995953⟩,⟨27,19,9,10347486990691⟩,⟨2,2,13,10347486941713⟩,⟨3,15,11,10347486987473⟩,⟨11,9,7,10347486995809⟩,⟨27,4,12,10347486975289⟩]
private theorem at3216751 : Packed 3216751 :=
  packed_of_table table3216751 (by decide +kernel) ⟨p10347486995957,p10347486995563,p10347486995953,p10347486990691,p10347486941713,p10347486987473,p10347486995809,p10347486975289,True.intro⟩ (by decide +kernel)

theorem span3216751 {m : ℕ} (lo : 3216751 ≤ m) (hi : m < 3216779) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216751
  · simpa only [same] using at3216751
  · exact False.elim (no_prime_in_gap (start:=3216752) (ds:=[2,3,2,5,2,17,2,3,2,149,2,11,2,3,2,29,2,883,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216779 : List Entry := [⟨2,8,7,10347667134653⟩,⟨3,11,3,10347667134751⟩,⟨11,9,4,10347667134809⟩,⟨27,15,2,10347667134257⟩,⟨2,13,8,10347667134169⟩,⟨3,10,9,10347667133633⟩,⟨11,17,6,10347667133191⟩,⟨27,21,11,10347667116001⟩]
private theorem at3216779 : Packed 3216779 :=
  packed_of_table table3216779 (by decide +kernel) ⟨p10347667134653,p10347667134751,p10347667134809,p10347667134257,p10347667134169,p10347667133633,p10347667133191,p10347667116001,True.intro⟩ (by decide +kernel)

theorem span3216779 {m : ℕ} (lo : 3216779 ≤ m) (hi : m < 3216781) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216779
  · simpa only [same] using at3216779
  · exact False.elim (no_prime_in_gap (start:=3216780) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216781 : List Entry := [⟨2,14,4,10347680001577⟩,⟨3,7,6,10347680001887⟩,⟨11,9,8,10347680001497⟩,⟨27,15,7,10347680001209⟩,⟨2,8,11,10347679994021⟩,⟨3,11,3,10347680001871⟩,⟨11,18,10,10347679996363⟩,⟨27,21,5,10347679991017⟩]
private theorem at3216781 : Packed 3216781 :=
  packed_of_table table3216781 (by decide +kernel) ⟨p10347680001577,p10347680001887,p10347680001497,p10347680001209,p10347679994021,p10347680001871,p10347679996363,p10347679991017,True.intro⟩ (by decide +kernel)

theorem span3216781 {m : ℕ} (lo : 3216781 ≤ m) (hi : m < 3216799) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216781
  · simpa only [same] using at3216781
  · exact False.elim (no_prime_in_gap (start:=3216782) (ds:=[2,3,2,5,2,7,2,3,2,17,2,103,2,3,2,71,2]) (by decide +kernel) (by omega) hi prime)

private def table3216799 : List Entry := [⟨2,7,7,10347795806221⟩,⟨3,11,6,10347795806251⟩,⟨11,12,2,10347795806267⟩,⟨27,2,9,10347795805271⟩,⟨2,22,4,10347795788683⟩,⟨3,3,8,10347795805961⟩,⟨11,18,5,10347795803803⟩,⟨27,15,10,10347795802793⟩]
private theorem at3216799 : Packed 3216799 :=
  packed_of_table table3216799 (by decide +kernel) ⟨p10347795806221,p10347795806251,p10347795806267,p10347795805271,p10347795788683,p10347795805961,p10347795803803,p10347795802793,True.intro⟩ (by decide +kernel)

theorem span3216799 {m : ℕ} (lo : 3216799 ≤ m) (hi : m < 3216827) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216799
  · simpa only [same] using at3216799
  · exact False.elim (no_prime_in_gap (start:=3216800) (ds:=[2,3,2,23,2,5,2,3,2,179,2,13,2,3,2,5,2,37,2,3,2,47,2,457,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216827 : List Entry := [⟨2,10,5,10347975947851⟩,⟨3,17,9,10347975945179⟩,⟨11,4,6,10347975947873⟩,⟨27,19,3,10347975943771⟩,⟨2,13,4,10347975947689⟩,⟨3,21,7,10347975936817⟩,⟨11,15,13,10347975893041⟩,⟨27,3,11,10347975940033⟩]
private theorem at3216827 : Packed 3216827 :=
  packed_of_table table3216827 (by decide +kernel) ⟨p10347975947851,p10347975945179,p10347975947873,p10347975943771,p10347975947689,p10347975936817,p10347975893041,p10347975940033,True.intro⟩ (by decide +kernel)

theorem span3216827 {m : ℕ} (lo : 3216827 ≤ m) (hi : m < 3216853) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216827
  · simpa only [same] using at3216827
  · exact False.elim (no_prime_in_gap (start:=3216828) (ds:=[2,7,2,3,2,19,2,5,2,3,2,31,2,1723,2,3,2,5,2,293,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3216853 : List Entry := [⟨2,11,8,10348143223081⟩,⟨3,10,6,10348143223493⟩,⟨11,16,3,10348143222629⟩,⟨27,7,9,10348143222467⟩,⟨2,5,16,10348142249437⟩,⟨3,6,10,10348143220579⟩,⟨11,18,7,10348143220867⟩,⟨27,21,11,10348143204769⟩]
private theorem at3216853 : Packed 3216853 :=
  packed_of_table table3216853 (by decide +kernel) ⟨p10348143223081,p10348143223493,p10348143222629,p10348143222467,p10348142249437,p10348143220579,p10348143220867,p10348143204769,True.intro⟩ (by decide +kernel)

theorem span3216853 {m : ℕ} (lo : 3216853 ≤ m) (hi : m < 3216881) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216853
  · simpa only [same] using at3216853
  · exact False.elim (no_prime_in_gap (start:=3216854) (ds:=[2,3,2,7,2,17,2,3,2,13,2,5,2,3,2,257,2,7,2,3,2,5,2,139,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216881 : List Entry := [⟨2,7,7,10348323367981⟩,⟨3,12,8,10348323367579⟩,⟨11,9,5,10348323368113⟩,⟨27,13,3,10348323367951⟩,⟨2,4,11,10348323360239⟩,⟨3,17,9,10348323365411⟩,⟨11,2,6,10348323368107⟩,⟨27,21,10,10348323354217⟩]
private theorem at3216881 : Packed 3216881 :=
  packed_of_table table3216881 (by decide +kernel) ⟨p10348323367981,p10348323367579,p10348323368113,p10348323367951,p10348323360239,p10348323365411,p10348323368107,p10348323354217,True.intro⟩ (by decide +kernel)

theorem span3216881 {m : ℕ} (lo : 3216881 ≤ m) (hi : m < 3216887) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216881
  · simpa only [same] using at3216881
  · exact False.elim (no_prime_in_gap (start:=3216882) (ds:=[2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216887 : List Entry := [⟨2,4,5,10348361970743⟩,⟨3,15,10,10348361967137⟩,⟨11,10,3,10348361970721⟩,⟨27,11,9,10348361969551⟩,⟨2,22,4,10348361953051⟩,⟨3,3,14,10348361828641⟩,⟨11,23,6,10348361942059⟩,⟨27,21,11,10348361951929⟩]
private theorem at3216887 : Packed 3216887 :=
  packed_of_table table3216887 (by decide +kernel) ⟨p10348361970743,p10348361967137,p10348361970721,p10348361969551,p10348361953051,p10348361828641,p10348361942059,p10348361951929,True.intro⟩ (by decide +kernel)

theorem span3216887 {m : ℕ} (lo : 3216887 ≤ m) (hi : m < 3216911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216887
  · simpa only [same] using at3216887
  · exact False.elim (no_prime_in_gap (start:=3216888) (ds:=[2,13,2,3,2,17,2,5,2,3,2,7,2,31,2,3,2,5,2,547,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216911 : List Entry := [⟨2,2,5,10348516381897⟩,⟨3,6,7,10348516381747⟩,⟨11,10,3,10348516381873⟩,⟨27,17,6,10348516380287⟩,⟨2,4,13,10348516327631⟩,⟨3,21,2,10348516370977⟩,⟨11,9,8,10348516381457⟩,⟨27,18,11,10348516371443⟩]
private theorem at3216911 : Packed 3216911 :=
  packed_of_table table3216911 (by decide +kernel) ⟨p10348516381897,p10348516381747,p10348516381873,p10348516380287,p10348516327631,p10348516370977,p10348516381457,p10348516371443,True.intro⟩ (by decide +kernel)

theorem span3216911 {m : ℕ} (lo : 3216911 ≤ m) (hi : m < 3216931) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216911
  · simpa only [same] using at3216911
  · exact False.elim (no_prime_in_gap (start:=3216912) (ds:=[2,7,2,3,2,11,2,1511,2,3,2,971,2,5,2,3,2,643,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
