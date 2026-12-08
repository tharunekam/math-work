import AdjacentEightKernel
import Adj3200001X3220000P295

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215963 : List Entry := [⟨2,5,4,10342418017357⟩,⟨3,11,3,10342418017279⟩,⟨11,2,9,10342418016223⟩,⟨27,21,2,10342418006449⟩,⟨2,7,10,10342418014333⟩,⟨3,17,6,10342418015711⟩,⟨11,18,7,10342418014627⟩,⟨27,14,15,10342417644919⟩]
private theorem at3215963 : Packed 3215963 :=
  packed_of_table table3215963 (by decide +kernel) ⟨p10342418017357,p10342418017279,p10342418016223,p10342418006449,p10342418014333,p10342418015711,p10342418014627,p10342417644919,True.intro⟩ (by decide +kernel)

theorem span3215963 {m : ℕ} (lo : 3215963 ≤ m) (hi : m < 3215977) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215963
  · simpa only [same] using at3215963
  · exact False.elim (no_prime_in_gap (start:=3215964) (ds:=[2,5,2,3,2,103,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215977 : List Entry := [⟨2,4,2,10342508064527⟩,⟨3,11,6,10342508064379⟩,⟨11,18,10,10342508058931⟩,⟨27,12,8,10342508063971⟩,⟨2,13,4,10342508064289⟩,⟨3,3,11,10342508056609⟩,⟨11,19,12,10342508039623⟩,⟨27,17,9,10342508061803⟩]
private theorem at3215977 : Packed 3215977 :=
  packed_of_table table3215977 (by decide +kernel) ⟨p10342508064527,p10342508064379,p10342508058931,p10342508063971,p10342508064289,p10342508056609,p10342508039623,p10342508061803,True.intro⟩ (by decide +kernel)

theorem span3215977 {m : ℕ} (lo : 3215977 ≤ m) (hi : m < 3215983) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215977
  · simpa only [same] using at3215977
  · exact False.elim (no_prime_in_gap (start:=3215978) (ds:=[2,3,2,61,2]) (by decide +kernel) (by omega) hi prime)

private def table3215983 : List Entry := [⟨2,20,13,10342546595237⟩,⟨3,11,3,10342546656199⟩,⟨11,7,6,10342546656223⟩,⟨27,15,7,10342546655537⟩,⟨2,26,2,10342546534897⟩,⟨3,6,10,10342546653259⟩,⟨11,24,5,10342546609907⟩,⟨27,3,11,10342546648393⟩]
private theorem at3215983 : Packed 3215983 :=
  packed_of_table table3215983 (by decide +kernel) ⟨p10342546595237,p10342546656199,p10342546656223,p10342546655537,p10342546534897,p10342546653259,p10342546609907,p10342546648393,True.intro⟩ (by decide +kernel)

theorem span3215983 {m : ℕ} (lo : 3215983 ≤ m) (hi : m < 3216007) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215983
  · simpa only [same] using at3215983
  · exact False.elim (no_prime_in_gap (start:=3215984) (ds:=[2,3,2,53,2,7,2,3,2,11,2,5,2,3,2,41,2,83,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216007 : List Entry := [⟨2,11,4,10342701023953⟩,⟨3,6,2,10342701024043⟩,⟨11,16,3,10342701023069⟩,⟨27,7,6,10342701023999⟩,⟨2,25,5,10342700949001⟩,⟨3,3,7,10342701023881⟩,⟨11,14,12,10342701002947⟩,⟨27,26,9,10342700901527⟩]
private theorem at3216007 : Packed 3216007 :=
  packed_of_table table3216007 (by decide +kernel) ⟨p10342701023953,p10342701024043,p10342701023069,p10342701023999,p10342700949001,p10342701023881,p10342701002947,p10342700901527,True.intro⟩ (by decide +kernel)

theorem span3216007 {m : ℕ} (lo : 3216007 ≤ m) (hi : m < 3216023) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216007
  · simpa only [same] using at3216007
  · exact False.elim (no_prime_in_gap (start:=3216008) (ds:=[2,3,2,79,2,29,2,3,2,7,2,421,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216023 : List Entry := [⟨2,4,7,10342803936359⟩,⟨3,11,6,10342803936379⟩,⟨11,3,8,10342803936097⟩,⟨27,8,12,10342803915799⟩,⟨2,19,4,10342803932341⟩,⟨3,14,3,10342803936151⟩,⟨11,2,9,10342803935383⟩,⟨27,21,13,10342803871321⟩]
private theorem at3216023 : Packed 3216023 :=
  packed_of_table table3216023 (by decide +kernel) ⟨p10342803936359,p10342803936379,p10342803936097,p10342803915799,p10342803932341,p10342803936151,p10342803935383,p10342803871321,True.intro⟩ (by decide +kernel)

theorem span3216023 {m : ℕ} (lo : 3216023 ≤ m) (hi : m < 3216029) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216023
  · simpa only [same] using at3216023
  · exact False.elim (no_prime_in_gap (start:=3216024) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216029 : List Entry := [⟨2,5,4,10342842528829⟩,⟨3,2,9,10342842527687⟩,⟨11,16,3,10342842527861⟩,⟨27,14,6,10342842528427⟩,⟨2,10,7,10342842528619⟩,⟨3,3,11,10342842520921⟩,⟨11,18,2,10342842526267⟩,⟨27,15,5,10342842528233⟩]
private theorem at3216029 : Packed 3216029 :=
  packed_of_table table3216029 (by decide +kernel) ⟨p10342842528829,p10342842527687,p10342842527861,p10342842528427,p10342842528619,p10342842520921,p10342842526267,p10342842528233,True.intro⟩ (by decide +kernel)

theorem span3216029 {m : ℕ} (lo : 3216029 ≤ m) (hi : m < 3216041) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216029
  · simpa only [same] using at3216029
  · exact False.elim (no_prime_in_gap (start:=3216030) (ds:=[2,7,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216041 : List Entry := [⟨2,2,4,10342919713673⟩,⟨3,3,5,10342919713657⟩,⟨11,15,8,10342919712641⟩,⟨27,13,3,10342919713471⟩,⟨2,7,2,10342919713669⟩,⟨3,9,7,10342919713481⟩,⟨11,17,6,10342919712031⟩,⟨27,10,9,10342919712497⟩]
private theorem at3216041 : Packed 3216041 :=
  packed_of_table table3216041 (by decide +kernel) ⟨p10342919713673,p10342919713657,p10342919712641,p10342919713471,p10342919713669,p10342919713481,p10342919712031,p10342919712497,True.intro⟩ (by decide +kernel)

theorem span3216041 {m : ℕ} (lo : 3216041 ≤ m) (hi : m < 3216047) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216041
  · simpa only [same] using at3216041
  · exact False.elim (no_prime_in_gap (start:=3216042) (ds:=[2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216047 : List Entry := [⟨2,4,5,10342958306183⟩,⟨3,14,3,10342958305831⟩,⟨11,9,7,10342958306017⟩,⟨27,5,6,10342958306167⟩,⟨2,13,4,10342958305969⟩,⟨3,15,2,10342958305601⟩,⟨11,2,9,10342958305063⟩,⟨27,12,8,10342958305651⟩]
private theorem at3216047 : Packed 3216047 :=
  packed_of_table table3216047 (by decide +kernel) ⟨p10342958306183,p10342958305831,p10342958306017,p10342958306167,p10342958305969,p10342958305601,p10342958305063,p10342958305651,True.intro⟩ (by decide +kernel)

theorem span3216047 {m : ℕ} (lo : 3216047 ≤ m) (hi : m < 3216049) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216047
  · simpa only [same] using at3216047
  · exact False.elim (no_prime_in_gap (start:=3216048) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216049 : List Entry := [⟨2,10,2,10342971170347⟩,⟨3,6,7,10342971170227⟩,⟨11,9,4,10342971170369⟩,⟨27,13,6,10342971170131⟩,⟨2,17,10,10342971165781⟩,⟨3,14,3,10342971170023⟩,⟨11,15,5,10342971169777⟩,⟨27,11,9,10342971169183⟩]
private theorem at3216049 : Packed 3216049 :=
  packed_of_table table3216049 (by decide +kernel) ⟨p10342971170347,p10342971170227,p10342971170369,p10342971170131,p10342971165781,p10342971170023,p10342971169777,p10342971169183,True.intro⟩ (by decide +kernel)

theorem span3216049 {m : ℕ} (lo : 3216049 ≤ m) (hi : m < 3216053) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216049
  · simpa only [same] using at3216049
  · exact False.elim (no_prime_in_gap (start:=3216050) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216053 : List Entry := [⟨2,4,10,10342996895783⟩,⟨3,6,5,10342996898779⟩,⟨11,15,7,10342996898041⟩,⟨27,3,8,10342996898393⟩,⟨2,19,4,10342996894621⟩,⟨3,7,9,10342996897643⟩,⟨11,16,6,10342996897769⟩,⟨27,18,2,10342996896251⟩]
private theorem at3216053 : Packed 3216053 :=
  packed_of_table table3216053 (by decide +kernel) ⟨p10342996895783,p10342996898779,p10342996898041,p10342996898393,p10342996894621,p10342996897643,p10342996897769,p10342996896251,True.intro⟩ (by decide +kernel)

theorem span3216053 {m : ℕ} (lo : 3216053 ≤ m) (hi : m < 3216061) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216053
  · simpa only [same] using at3216053
  · exact False.elim (no_prime_in_gap (start:=3216054) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
