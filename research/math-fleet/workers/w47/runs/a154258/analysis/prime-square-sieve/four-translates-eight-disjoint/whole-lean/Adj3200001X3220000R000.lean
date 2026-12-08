import AdjacentEightKernel
import Adj3200001X3220000P204
import Adj3200001X3220000P205

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem span3200001 {m : ℕ} (lo : 3200001 ≤ m) (hi : m < 3200003) (prime : Nat.Prime m) : Packed m := by
  exact False.elim (no_prime_in_gap (start:=3200001) (ds:=[3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200003 : List Entry := [⟨2,5,4,10240019199997⟩,⟨3,11,3,10240019199919⟩,⟨11,3,8,10240019199577⟩,⟨27,9,7,10240019199833⟩,⟨2,8,2,10240019199989⟩,⟨3,18,5,10240019197403⟩,⟨11,2,9,10240019198863⟩,⟨27,15,10,10240019196401⟩]
private theorem at3200003 : Packed 3200003 :=
  packed_of_table table3200003 (by decide +kernel) ⟨p10240019199997,p10240019199919,p10240019199577,p10240019199833,p10240019199989,p10240019197403,p10240019198863,p10240019196401,True.intro⟩ (by decide +kernel)

theorem span3200003 {m : ℕ} (lo : 3200003 ≤ m) (hi : m < 3200027) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200003
  · simpa only [same] using at3200003
  · exact False.elim (no_prime_in_gap (start:=3200004) (ds:=[2,5,2,3,2,41,2,751,2,3,2,5,2,43,2,3,2,11,2,449,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200027 : List Entry := [⟨2,7,7,10240172800549⟩,⟨3,15,10,10240172797097⟩,⟨11,5,12,10240172779999⟩,⟨27,13,3,10240172800519⟩,⟨2,16,2,10240172799743⟩,⟨3,18,14,10240172656019⟩,⟨11,3,16,10240171826569⟩,⟨27,6,8,10240172800307⟩]
private theorem at3200027 : Packed 3200027 :=
  packed_of_table table3200027 (by decide +kernel) ⟨p10240172800549,p10240172797097,p10240172779999,p10240172800519,p10240172799743,p10240172656019,p10240171826569,p10240172800307,True.intro⟩ (by decide +kernel)

theorem span3200027 {m : ℕ} (lo : 3200027 ≤ m) (hi : m < 3200033) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200027
  · simpa only [same] using at3200027
  · exact False.elim (no_prime_in_gap (start:=3200028) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200033 : List Entry := [⟨2,17,5,10240211199469⟩,⟨3,12,4,10240211200939⟩,⟨11,3,8,10240211200657⟩,⟨27,9,7,10240211200913⟩,⟨2,2,13,10240211146801⟩,⟨3,14,6,10240211200651⟩,⟨11,5,12,10240211180359⟩,⟨27,13,9,10240211199727⟩]
private theorem at3200033 : Packed 3200033 :=
  packed_of_table table3200033 (by decide +kernel) ⟨p10240211199469,p10240211200939,p10240211200657,p10240211200913,p10240211146801,p10240211200651,p10240211180359,p10240211199727,True.intro⟩ (by decide +kernel)

theorem span3200033 {m : ℕ} (lo : 3200033 ≤ m) (hi : m < 3200039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200033
  · simpa only [same] using at3200033
  · exact False.elim (no_prime_in_gap (start:=3200034) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200039 : List Entry := [⟨2,7,4,10240249601501⟩,⟨3,13,3,10240249601287⟩,⟨11,8,6,10240249601447⟩,⟨27,18,2,10240249598963⟩,⟨2,5,8,10240249601077⟩,⟨3,14,9,10240249599991⟩,⟨11,9,10,10240249598473⟩,⟨27,15,11,10240249593017⟩]
private theorem at3200039 : Packed 3200039 :=
  packed_of_table table3200039 (by decide +kernel) ⟨p10240249601501,p10240249601287,p10240249601447,p10240249598963,p10240249601077,p10240249599991,p10240249598473,p10240249593017,True.intro⟩ (by decide +kernel)

theorem span3200039 {m : ℕ} (lo : 3200039 ≤ m) (hi : m < 3200051) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200039
  · simpa only [same] using at3200039
  · exact False.elim (no_prime_in_gap (start:=3200040) (ds:=[2,13,2,3,2,5,2,113,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200051 : List Entry := [⟨2,4,2,10240326402599⟩,⟨3,9,7,10240326402401⟩,⟨11,10,9,10240326401401⟩,⟨27,14,3,10240326402247⟩,⟨2,17,10,10240326397981⟩,⟨3,21,4,10240326391649⟩,⟨11,7,12,10240326381863⟩,⟨27,3,13,10240326348337⟩]
private theorem at3200051 : Packed 3200051 :=
  packed_of_table table3200051 (by decide +kernel) ⟨p10240326402599,p10240326402401,p10240326401401,p10240326402247,p10240326397981,p10240326391649,p10240326381863,p10240326348337,True.intro⟩ (by decide +kernel)

theorem span3200051 {m : ℕ} (lo : 3200051 ≤ m) (hi : m < 3200069) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200051
  · simpa only [same] using at3200051
  · exact False.elim (no_prime_in_gap (start:=3200052) (ds:=[2,79,2,3,2,7,2,23,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200069 : List Entry := [⟨2,5,4,10240441604749⟩,⟨3,7,3,10240441604747⟩,⟨11,15,2,10240441604161⟩,⟨27,18,11,10240441594283⟩,⟨2,2,7,10240441604593⟩,⟨3,17,6,10240441603103⟩,⟨11,12,10,10240441601603⟩,⟨27,4,12,10240441584049⟩]
private theorem at3200069 : Packed 3200069 :=
  packed_of_table table3200069 (by decide +kernel) ⟨p10240441604749,p10240441604747,p10240441604161,p10240441594283,p10240441604593,p10240441603103,p10240441601603,p10240441584049,True.intro⟩ (by decide +kernel)

theorem span3200069 {m : ℕ} (lo : 3200069 ≤ m) (hi : m < 3200081) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200069
  · simpa only [same] using at3200069
  · exact False.elim (no_prime_in_gap (start:=3200070) (ds:=[2,7,2,3,2,5,2,487,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200081 : List Entry := [⟨2,10,4,10240518406499⟩,⟨3,13,6,10240518406267⟩,⟨11,12,2,10240518406427⟩,⟨27,5,9,10240518405427⟩,⟨2,2,11,10240518398641⟩,⟨3,16,12,10240518384841⟩,⟨11,17,3,10240518404971⟩,⟨27,9,10,10240518403529⟩]
private theorem at3200081 : Packed 3200081 :=
  packed_of_table table3200081 (by decide +kernel) ⟨p10240518406499,p10240518406267,p10240518406427,p10240518405427,p10240518398641,p10240518384841,p10240518404971,p10240518403529,True.intro⟩ (by decide +kernel)

theorem span3200081 {m : ℕ} (lo : 3200081 ≤ m) (hi : m < 3200111) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200081
  · simpa only [same] using at3200081
  · exact False.elim (no_prime_in_gap (start:=3200082) (ds:=[2,509,2,3,2,11,2,47,2,3,2,13,2,5,2,3,2,7,2,59,2,3,2,5,2,103,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200111 : List Entry := [⟨2,2,5,10240710412297⟩,⟨3,3,8,10240710411881⟩,⟨11,9,7,10240710412129⟩,⟨27,15,10,10240710408713⟩,⟨2,17,4,10240710410717⟩,⟨3,11,9,10240710411079⟩,⟨11,20,6,10240710405503⟩,⟨27,4,12,10240710391609⟩]
private theorem at3200111 : Packed 3200111 :=
  packed_of_table table3200111 (by decide +kernel) ⟨p10240710412297,p10240710411881,p10240710412129,p10240710408713,p10240710410717,p10240710411079,p10240710405503,p10240710391609,True.intro⟩ (by decide +kernel)

theorem span3200111 {m : ℕ} (lo : 3200111 ≤ m) (hi : m < 3200117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200111
  · simpa only [same] using at3200111
  · exact False.elim (no_prime_in_gap (start:=3200112) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200117 : List Entry := [⟨2,5,4,10240748813677⟩,⟨3,7,9,10240748812523⟩,⟨11,16,3,10240748812709⟩,⟨27,18,2,10240748811131⟩,⟨2,10,5,10240748813611⟩,⟨3,9,11,10240748805737⟩,⟨11,12,10,10240748810531⟩,⟨27,19,6,10240748809471⟩]
private theorem at3200117 : Packed 3200117 :=
  packed_of_table table3200117 (by decide +kernel) ⟨p10240748813677,p10240748812523,p10240748812709,p10240748811131,p10240748813611,p10240748805737,p10240748810531,p10240748809471,True.intro⟩ (by decide +kernel)

theorem span3200117 {m : ℕ} (lo : 3200117 ≤ m) (hi : m < 3200123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200117
  · simpa only [same] using at3200117
  · exact False.elim (no_prime_in_gap (start:=3200118) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
