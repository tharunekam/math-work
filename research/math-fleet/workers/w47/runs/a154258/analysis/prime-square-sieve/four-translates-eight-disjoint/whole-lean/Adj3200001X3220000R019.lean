import AdjacentEightKernel
import Adj3200001X3220000P220

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202513 : List Entry := [⟨2,7,8,10256089514717⟩,⟨3,9,2,10256089515137⟩,⟨11,16,6,10256089514129⟩,⟨27,11,9,10256089513951⟩,⟨2,10,10,10256089512091⟩,⟨3,18,5,10256089512563⟩,⟨11,19,12,10256089490263⟩,⟨27,6,14,10256089373059⟩]
private theorem at3202513 : Packed 3202513 :=
  packed_of_table table3202513 (by decide +kernel) ⟨p10256089514717,p10256089515137,p10256089514129,p10256089513951,p10256089512091,p10256089512563,p10256089490263,p10256089373059,True.intro⟩ (by decide +kernel)

theorem span3202513 {m : ℕ} (lo : 3202513 ≤ m) (hi : m < 3202519) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202513
  · simpa only [same] using at3202513
  · exact False.elim (no_prime_in_gap (start:=3202514) (ds:=[2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3202519 : List Entry := [⟨2,4,2,10256127945359⟩,⟨3,6,4,10256127945347⟩,⟨11,20,6,10256127938543⟩,⟨27,10,9,10256127944177⟩,⟨2,16,10,10256127941351⟩,⟨3,14,3,10256127944983⟩,⟨11,11,12,10256127924547⟩,⟨27,18,11,10256127934883⟩]
private theorem at3202519 : Packed 3202519 :=
  packed_of_table table3202519 (by decide +kernel) ⟨p10256127945359,p10256127945347,p10256127938543,p10256127944177,p10256127941351,p10256127944983,p10256127924547,p10256127934883,True.intro⟩ (by decide +kernel)

theorem span3202519 {m : ℕ} (lo : 3202519 ≤ m) (hi : m < 3202523) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202519
  · simpa only [same] using at3202519
  · exact False.elim (no_prime_in_gap (start:=3202520) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202523 : List Entry := [⟨2,5,4,10256153565517⟩,⟨3,11,3,10256153565439⟩,⟨11,4,9,10256153564381⟩,⟨27,6,7,10256153565379⟩,⟨2,8,2,10256153565509⟩,⟨3,17,6,10256153563871⟩,⟨11,19,12,10256153540623⟩,⟨27,12,8,10256153564971⟩]
private theorem at3202523 : Packed 3202523 :=
  packed_of_table table3202523 (by decide +kernel) ⟨p10256153565517,p10256153565439,p10256153564381,p10256153565379,p10256153565509,p10256153563871,p10256153540623,p10256153564971,True.intro⟩ (by decide +kernel)

theorem span3202523 {m : ℕ} (lo : 3202523 ≤ m) (hi : m < 3202531) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202523
  · simpa only [same] using at3202523
  · exact False.elim (no_prime_in_gap (start:=3202524) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3202531 : List Entry := [⟨2,5,4,10256204805949⟩,⟨3,10,9,10256204804753⟩,⟨11,2,6,10256204805907⟩,⟨27,13,3,10256204805751⟩,⟨2,8,7,10256204805773⟩,⟨3,22,12,10256204767517⟩,⟨11,15,8,10256204804921⟩,⟨27,9,10,10256204802929⟩]
private theorem at3202531 : Packed 3202531 :=
  packed_of_table table3202531 (by decide +kernel) ⟨p10256204805949,p10256204804753,p10256204805907,p10256204805751,p10256204805773,p10256204767517,p10256204804921,p10256204802929,True.intro⟩ (by decide +kernel)

theorem span3202531 {m : ℕ} (lo : 3202531 ≤ m) (hi : m < 3202541) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202531
  · simpa only [same] using at3202531
  · exact False.elim (no_prime_in_gap (start:=3202532) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202541 : List Entry := [⟨2,10,4,10256268856619⟩,⟨3,7,6,10256268856607⟩,⟨11,9,7,10256268856489⟩,⟨27,19,9,10256268851371⟩,⟨2,2,10,10256268853657⟩,⟨3,21,2,10256268845737⟩,⟨11,18,8,10256268853667⟩,⟨27,15,14,10256268713969⟩]
private theorem at3202541 : Packed 3202541 :=
  packed_of_table table3202541 (by decide +kernel) ⟨p10256268856619,p10256268856607,p10256268856489,p10256268851371,p10256268853657,p10256268845737,p10256268853667,p10256268713969,True.intro⟩ (by decide +kernel)

theorem span3202541 {m : ℕ} (lo : 3202541 ≤ m) (hi : m < 3202603) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202541
  · simpa only [same] using at3202541
  · exact False.elim (no_prime_in_gap (start:=3202542) (ds:=[2,23,2,3,2,421,2,7,2,3,2,709,2,5,2,3,2,127,2,61,2,3,2,5,2,461,2,3,2,463,2,11,2,3,2,7,2,17,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,43,2,3,2,503,2]) (by decide +kernel) (by omega) hi prime)

private def table3202603 : List Entry := [⟨2,17,5,10256665973989⟩,⟨3,11,9,10256665974367⟩,⟨11,10,3,10256665975561⟩,⟨27,7,6,10256665975559⟩,⟨2,4,11,10256665967687⟩,⟨3,15,14,10256665832873⟩,⟨11,3,8,10256665975177⟩,⟨27,18,2,10256665973051⟩]
private theorem at3202603 : Packed 3202603 :=
  packed_of_table table3202603 (by decide +kernel) ⟨p10256665973989,p10256665974367,p10256665975561,p10256665975559,p10256665967687,p10256665832873,p10256665975177,p10256665973051,True.intro⟩ (by decide +kernel)

theorem span3202603 {m : ℕ} (lo : 3202603 ≤ m) (hi : m < 3202607) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202603
  · simpa only [same] using at3202603
  · exact False.elim (no_prime_in_gap (start:=3202604) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202607 : List Entry := [⟨2,4,5,10256691596423⟩,⟨3,3,8,10256691596009⟩,⟨11,12,7,10256691596147⟩,⟨27,10,6,10256691596357⟩,⟨2,16,2,10256691595463⟩,⟨3,13,12,10256691575483⟩,⟨11,18,10,10256691590851⟩,⟨27,7,9,10256691595307⟩]
private theorem at3202607 : Packed 3202607 :=
  packed_of_table table3202607 (by decide +kernel) ⟨p10256691596423,p10256691596009,p10256691596147,p10256691596357,p10256691595463,p10256691575483,p10256691590851,p10256691595307,True.intro⟩ (by decide +kernel)

theorem span3202607 {m : ℕ} (lo : 3202607 ≤ m) (hi : m < 3202663) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202607
  · simpa only [same] using at3202607
  · exact False.elim (no_prime_in_gap (start:=3202608) (ds:=[2,37,2,3,2,17,2,5,2,3,2,7,2,19,2,3,2,5,2,47,2,3,2,53,2,7,2,3,2,389,2,11,2,3,2,157,2,5,2,3,2,97,2,317,2,3,2,5,2,1409,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3202663 : List Entry := [⟨2,2,8,10257050291129⟩,⟨3,19,6,10257050287327⟩,⟨11,10,9,10257050290369⟩,⟨27,15,10,10257050287961⟩,⟨2,16,2,10257050290583⟩,⟨3,13,12,10257050270603⟩,⟨11,18,7,10257050288827⟩,⟨27,22,3,10257050273881⟩]
private theorem at3202663 : Packed 3202663 :=
  packed_of_table table3202663 (by decide +kernel) ⟨p10257050291129,p10257050287327,p10257050290369,p10257050287961,p10257050290583,p10257050270603,p10257050288827,p10257050273881,True.intro⟩ (by decide +kernel)

theorem span3202663 {m : ℕ} (lo : 3202663 ≤ m) (hi : m < 3202669) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202663
  · simpa only [same] using at3202663
  · exact False.elim (no_prime_in_gap (start:=3202664) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3202669 : List Entry := [⟨2,2,7,10257088723393⟩,⟨3,14,3,10257088723183⟩,⟨11,3,8,10257088723129⟩,⟨27,15,5,10257088722953⟩,⟨2,4,11,10257088715639⟩,⟨3,21,2,10257088712617⟩,⟨11,9,10,10257088720513⟩,⟨27,5,15,10257088351483⟩]
private theorem at3202669 : Packed 3202669 :=
  packed_of_table table3202669 (by decide +kernel) ⟨p10257088723393,p10257088723183,p10257088723129,p10257088722953,p10257088715639,p10257088712617,p10257088720513,p10257088351483,True.intro⟩ (by decide +kernel)

theorem span3202669 {m : ℕ} (lo : 3202669 ≤ m) (hi : m < 3202679) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202669
  · simpa only [same] using at3202669
  · exact False.elim (no_prime_in_gap (start:=3202670) (ds:=[2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202679 : List Entry := [⟨2,5,4,10257152777029⟩,⟨3,3,5,10257152777017⟩,⟨11,8,6,10257152776967⟩,⟨27,13,9,10257152775679⟩,⟨2,10,10,10257152773963⟩,⟨3,18,2,10257152774459⟩,⟨11,25,12,10257152681291⟩,⟨27,15,13,10257152722169⟩]
private theorem at3202679 : Packed 3202679 :=
  packed_of_table table3202679 (by decide +kernel) ⟨p10257152777029,p10257152777017,p10257152776967,p10257152775679,p10257152773963,p10257152774459,p10257152681291,p10257152722169,True.intro⟩ (by decide +kernel)

theorem span3202679 {m : ℕ} (lo : 3202679 ≤ m) (hi : m < 3202687) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202679
  · simpa only [same] using at3202679
  · exact False.elim (no_prime_in_gap (start:=3202680) (ds:=[2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
