import AdjacentEightKernel
import Adj3200001X3220000P253
import Adj3200001X3220000P254

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208573 : List Entry := [⟨2,11,4,10294940696233⟩,⟨3,10,6,10294940696213⟩,⟨11,6,8,10294940695891⟩,⟨27,9,7,10294940696153⟩,⟨2,17,10,10294940691709⟩,⟨3,27,5,10294940499889⟩,⟨11,20,3,10294940689571⟩,⟨27,3,11,10294940688433⟩]
private theorem at3208573 : Packed 3208573 :=
  packed_of_table table3208573 (by decide +kernel) ⟨p10294940696233,p10294940696213,p10294940695891,p10294940696153,p10294940691709,p10294940499889,p10294940689571,p10294940688433,True.intro⟩ (by decide +kernel)

theorem span3208573 {m : ℕ} (lo : 3208573 ≤ m) (hi : m < 3208607) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208573
  · simpa only [same] using at3208573
  · exact False.elim (no_prime_in_gap (start:=3208574) (ds:=[2,3,2,337,2,11,2,3,2,7,2,5,2,3,2,29,2,569,2,3,2,5,2,7,2,3,2,11,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208607 : List Entry := [⟨2,4,5,10295158880423⟩,⟨3,13,9,10295158879063⟩,⟨11,10,6,10295158880341⟩,⟨27,6,11,10295158872547⟩,⟨2,8,7,10295158880261⟩,⟨3,21,10,10295158866481⟩,⟨11,14,12,10295158859347⟩,⟨27,24,4,10295158834099⟩]
private theorem at3208607 : Packed 3208607 :=
  packed_of_table table3208607 (by decide +kernel) ⟨p10295158880423,p10295158879063,p10295158880341,p10295158872547,p10295158880261,p10295158866481,p10295158859347,p10295158834099,True.intro⟩ (by decide +kernel)

theorem span3208607 {m : ℕ} (lo : 3208607 ≤ m) (hi : m < 3208613) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208607
  · simpa only [same] using at3208607
  · exact False.elim (no_prime_in_gap (start:=3208608) (ds:=[2,107,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208613 : List Entry := [⟨2,2,4,10295197383761⟩,⟨3,14,3,10295197383391⟩,⟨11,4,9,10295197382621⟩,⟨27,6,10,10295197380763⟩,⟨2,16,2,10295197382783⟩,⟨3,17,6,10295197382111⟩,⟨11,9,13,10295197329457⟩,⟨27,24,8,10295197336987⟩]
private theorem at3208613 : Packed 3208613 :=
  packed_of_table table3208613 (by decide +kernel) ⟨p10295197383761,p10295197383391,p10295197382621,p10295197380763,p10295197382783,p10295197382111,p10295197329457,p10295197336987,True.intro⟩ (by decide +kernel)

theorem span3208613 {m : ℕ} (lo : 3208613 ≤ m) (hi : m < 3208657) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208613
  · simpa only [same] using at3208613
  · exact False.elim (no_prime_in_gap (start:=3208614) (ds:=[2,5,2,3,2,41,2,13,2,3,2,5,2,1103,2,3,2,17,2,109,2,3,2,503,2,7,2,3,2,47,2,5,2,3,2,443,2,439,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208657 : List Entry := [⟨2,2,8,10295479743209⟩,⟨3,10,6,10295479743533⟩,⟨11,9,7,10295479743457⟩,⟨27,7,9,10295479742507⟩,⟨2,17,5,10295479742029⟩,⟨3,3,11,10295479735729⟩,⟨11,15,2,10295479743049⟩,⟨27,21,4,10295479732721⟩]
private theorem at3208657 : Packed 3208657 :=
  packed_of_table table3208657 (by decide +kernel) ⟨p10295479743209,p10295479743533,p10295479743457,p10295479742507,p10295479742029,p10295479735729,p10295479743049,p10295479732721,True.intro⟩ (by decide +kernel)

theorem span3208657 {m : ℕ} (lo : 3208657 ≤ m) (hi : m < 3208679) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208657
  · simpa only [same] using at3208657
  · exact False.elim (no_prime_in_gap (start:=3208658) (ds:=[2,3,2,23,2,19,2,3,2,7,2,101,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208679 : List Entry := [⟨2,2,5,10295620925017⟩,⟨3,11,3,10295620924951⟩,⟨11,10,6,10295620924933⟩,⟨27,6,8,10295620924619⟩,⟨2,13,4,10295620924801⟩,⟨3,5,9,10295620923883⟩,⟨11,12,2,10295620924907⟩,⟨27,18,10,10295620919459⟩]
private theorem at3208679 : Packed 3208679 :=
  packed_of_table table3208679 (by decide +kernel) ⟨p10295620925017,p10295620924951,p10295620924933,p10295620924619,p10295620924801,p10295620923883,p10295620924907,p10295620919459,True.intro⟩ (by decide +kernel)

theorem span3208679 {m : ℕ} (lo : 3208679 ≤ m) (hi : m < 3208687) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208679
  · simpa only [same] using at3208679
  · exact False.elim (no_prime_in_gap (start:=3208680) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208687 : List Entry := [⟨2,20,10,10295672254181⟩,⟨3,14,6,10295672263531⟩,⟨11,16,3,10295672262989⟩,⟨27,12,4,10295672263843⟩,⟨2,22,8,10295672245819⟩,⟨3,11,9,10295672262727⟩,⟨11,10,12,10295672243189⟩,⟨27,18,5,10295672261387⟩]
private theorem at3208687 : Packed 3208687 :=
  packed_of_table table3208687 (by decide +kernel) ⟨p10295672254181,p10295672263531,p10295672262989,p10295672263843,p10295672245819,p10295672262727,p10295672243189,p10295672261387,True.intro⟩ (by decide +kernel)

theorem span3208687 {m : ℕ} (lo : 3208687 ≤ m) (hi : m < 3208691) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208687
  · simpa only [same] using at3208687
  · exact False.elim (no_prime_in_gap (start:=3208688) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208691 : List Entry := [⟨2,7,4,10295697933461⟩,⟨3,21,10,10295697919513⟩,⟨11,3,8,10295697933049⟩,⟨27,9,5,10295697933449⟩,⟨2,8,7,10295697933293⟩,⟨3,22,6,10295697915709⟩,⟨11,10,9,10295697932281⟩,⟨27,14,3,10295697933127⟩]
private theorem at3208691 : Packed 3208691 :=
  packed_of_table table3208691 (by decide +kernel) ⟨p10295697933461,p10295697919513,p10295697933049,p10295697933449,p10295697933293,p10295697915709,p10295697932281,p10295697933127,True.intro⟩ (by decide +kernel)

theorem span3208691 {m : ℕ} (lo : 3208691 ≤ m) (hi : m < 3208693) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208691
  · simpa only [same] using at3208691
  · exact False.elim (no_prime_in_gap (start:=3208692) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208693 : List Entry := [⟨2,11,4,10295710768153⟩,⟨3,5,6,10295710768183⟩,⟨11,15,7,10295710767481⟩,⟨27,6,10,10295710765243⟩,⟨2,23,2,10295710739593⟩,⟨3,14,12,10295710747139⟩,⟨11,4,9,10295710767101⟩,⟨27,3,11,10295710760353⟩]
private theorem at3208693 : Packed 3208693 :=
  packed_of_table table3208693 (by decide +kernel) ⟨p10295710768153,p10295710768183,p10295710767481,p10295710765243,p10295710739593,p10295710747139,p10295710767101,p10295710760353,True.intro⟩ (by decide +kernel)

theorem span3208693 {m : ℕ} (lo : 3208693 ≤ m) (hi : m < 3208721) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208693
  · simpa only [same] using at3208693
  · exact False.elim (no_prime_in_gap (start:=3208694) (ds:=[2,3,2,67,2,13,2,3,2,43,2,5,2,3,2,7,2,11,2,3,2,5,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208721 : List Entry := [⟨2,8,5,10295890455797⟩,⟨3,11,3,10295890455751⟩,⟨11,4,9,10295890454693⟩,⟨27,12,8,10295890455283⟩,⟨2,10,7,10295890455619⟩,⟨3,17,6,10295890454183⟩,⟨11,18,2,10295890453267⟩,⟨27,15,10,10295890452233⟩]
private theorem at3208721 : Packed 3208721 :=
  packed_of_table table3208721 (by decide +kernel) ⟨p10295890455797,p10295890455751,p10295890454693,p10295890455283,p10295890455619,p10295890454183,p10295890453267,p10295890452233,True.intro⟩ (by decide +kernel)

theorem span3208721 {m : ℕ} (lo : 3208721 ≤ m) (hi : m < 3208727) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208721
  · simpa only [same] using at3208721
  · exact False.elim (no_prime_in_gap (start:=3208722) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208727 : List Entry := [⟨2,10,7,10295928960307⟩,⟨3,11,3,10295928960439⟩,⟨11,2,9,10295928959383⟩,⟨27,13,6,10295928960259⟩,⟨2,20,5,10295928953741⟩,⟨3,15,10,10295928956897⟩,⟨11,24,2,10295928914171⟩,⟨27,3,8,10295928960113⟩]
private theorem at3208727 : Packed 3208727 :=
  packed_of_table table3208727 (by decide +kernel) ⟨p10295928960307,p10295928960439,p10295928959383,p10295928960259,p10295928953741,p10295928956897,p10295928914171,p10295928960113,True.intro⟩ (by decide +kernel)

theorem span3208727 {m : ℕ} (lo : 3208727 ≤ m) (hi : m < 3208729) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208727
  · simpa only [same] using at3208727
  · exact False.elim (no_prime_in_gap (start:=3208728) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
