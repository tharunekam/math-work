import AdjacentEightKernel
import Adj3200001X3220000P304
import Adj3200001X3220000P305

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217537 : List Entry := [⟨2,10,4,10352544346307⟩,⟨3,2,3,10352544346367⟩,⟨11,12,5,10352544346211⟩,⟨27,4,12,10352544325657⟩,⟨2,14,8,10352544345553⟩,⟨3,15,2,10352544345761⟩,⟨11,16,6,10352544345329⟩,⟨27,6,13,10352544292099⟩]
private theorem at3217537 : Packed 3217537 :=
  packed_of_table table3217537 (by decide +kernel) ⟨p10352544346307,p10352544346367,p10352544346211,p10352544325657,p10352544345553,p10352544345761,p10352544345329,p10352544292099,True.intro⟩ (by decide +kernel)

theorem span3217537 {m : ℕ} (lo : 3217537 ≤ m) (hi : m < 3217547) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217537
  · simpa only [same] using at3217537
  · exact False.elim (no_prime_in_gap (start:=3217538) (ds:=[2,3,2,67,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217547 : List Entry := [⟨2,10,5,10352608697131⟩,⟨3,9,2,10352608697177⟩,⟨11,20,3,10352608690451⟩,⟨27,15,7,10352608696457⟩,⟨2,2,11,10352608689289⟩,⟨3,14,9,10352608695679⟩,⟨11,17,15,10352608323523⟩,⟨27,22,6,10352608679461⟩]
private theorem at3217547 : Packed 3217547 :=
  packed_of_table table3217547 (by decide +kernel) ⟨p10352608697131,p10352608697177,p10352608690451,p10352608696457,p10352608689289,p10352608695679,p10352608323523,p10352608679461,True.intro⟩ (by decide +kernel)

theorem span3217547 {m : ℕ} (lo : 3217547 ≤ m) (hi : m < 3217549) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217547
  · simpa only [same] using at3217547
  · exact False.elim (no_prime_in_gap (start:=3217548) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3217549 : List Entry := [⟨2,10,4,10352621567339⟩,⟨3,15,10,10352621563769⟩,⟨11,20,9,10352621559491⟩,⟨27,14,3,10352621567047⟩,⟨2,5,8,10352621566957⟩,⟨3,9,13,10352621513081⟩,⟨11,11,12,10352621546587⟩,⟨27,21,7,10352621556313⟩]
private theorem at3217549 : Packed 3217549 :=
  packed_of_table table3217549 (by decide +kernel) ⟨p10352621567339,p10352621563769,p10352621559491,p10352621567047,p10352621566957,p10352621513081,p10352621546587,p10352621556313,True.intro⟩ (by decide +kernel)

theorem span3217549 {m : ℕ} (lo : 3217549 ≤ m) (hi : m < 3217553) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217549
  · simpa only [same] using at3217549
  · exact False.elim (no_prime_in_gap (start:=3217550) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217553 : List Entry := [⟨2,7,4,10352647307789⟩,⟨3,10,3,10352647307753⟩,⟨11,9,7,10352647307617⟩,⟨27,2,9,10352647306679⟩,⟨2,16,2,10352647306823⟩,⟨3,6,8,10352647307363⟩,⟨11,18,5,10352647305211⟩,⟨27,15,10,10352647304201⟩]
private theorem at3217553 : Packed 3217553 :=
  packed_of_table table3217553 (by decide +kernel) ⟨p10352647307789,p10352647307753,p10352647307617,p10352647306679,p10352647306823,p10352647307363,p10352647305211,p10352647304201,True.intro⟩ (by decide +kernel)

theorem span3217553 {m : ℕ} (lo : 3217553 ≤ m) (hi : m < 3217559) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217553
  · simpa only [same] using at3217553
  · exact False.elim (no_prime_in_gap (start:=3217554) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217559 : List Entry := [⟨2,4,2,10352685918479⟩,⟨3,6,7,10352685918307⟩,⟨11,8,3,10352685918467⟩,⟨27,12,8,10352685917923⟩,⟨2,10,11,10352685910507⟩,⟨3,13,6,10352685918187⟩,⟨11,7,9,10352685917323⟩,⟨27,9,10,10352685915449⟩]
private theorem at3217559 : Packed 3217559 :=
  packed_of_table table3217559 (by decide +kernel) ⟨p10352685918479,p10352685918307,p10352685918467,p10352685917923,p10352685910507,p10352685918187,p10352685917323,p10352685915449,True.intro⟩ (by decide +kernel)

theorem span3217559 {m : ℕ} (lo : 3217559 ≤ m) (hi : m < 3217619) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217559
  · simpa only [same] using at3217559
  · exact False.elim (no_prime_in_gap (start:=3217560) (ds:=[2,43,2,3,2,5,2,61,2,3,2,7,2,17,2,3,2,11,2,29,2,3,2,31,2,5,2,3,2,167,2,13,2,3,2,5,2,107,2,3,2,197,2,409,2,3,2,17,2,487,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217619 : List Entry := [⟨2,2,7,10353072028993⟩,⟨3,9,2,10353072029129⟩,⟨11,3,8,10353072028729⟩,⟨27,18,11,10353072018683⟩,⟨2,16,5,10353072028151⟩,⟨3,13,3,10353072028927⟩,⟨11,17,9,10353072026419⟩,⟨27,4,12,10353072008449⟩]
private theorem at3217619 : Packed 3217619 :=
  packed_of_table table3217619 (by decide +kernel) ⟨p10353072028993,p10353072029129,p10353072028729,p10353072018683,p10353072028151,p10353072028927,p10353072026419,p10353072008449,True.intro⟩ (by decide +kernel)

theorem span3217619 {m : ℕ} (lo : 3217619 ≤ m) (hi : m < 3217633) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217619
  · simpa only [same] using at3217619
  · exact False.elim (no_prime_in_gap (start:=3217620) (ds:=[2,11,2,3,2,5,2,7,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3217633 : List Entry := [⟨2,4,7,10353162122519⟩,⟨3,11,3,10353162122599⟩,⟨11,12,5,10353162122531⟩,⟨27,18,2,10353162120131⟩,⟨2,16,10,10353162118679⟩,⟨3,10,9,10353162121481⟩,⟨11,3,8,10353162122257⟩,⟨27,14,12,10353162101603⟩]
private theorem at3217633 : Packed 3217633 :=
  packed_of_table table3217633 (by decide +kernel) ⟨p10353162122519,p10353162122599,p10353162122531,p10353162120131,p10353162118679,p10353162121481,p10353162122257,p10353162101603,True.intro⟩ (by decide +kernel)

theorem span3217633 {m : ℕ} (lo : 3217633 ≤ m) (hi : m < 3217663) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217633
  · simpa only [same] using at3217633
  · exact False.elim (no_prime_in_gap (start:=3217634) (ds:=[2,3,2,29,2,41,2,3,2,11,2,5,2,3,2,71,2,331,2,3,2,5,2,239,2,3,2,83,2]) (by decide +kernel) (by omega) hi prime)

private def table3217663 : List Entry := [⟨2,8,2,10353355181549⟩,⟨3,6,8,10353355181123⟩,⟨11,20,6,10353355174751⟩,⟨27,10,3,10353355181537⟩,⟨2,16,5,10353355180559⟩,⟨3,13,9,10353355180183⟩,⟨11,7,12,10353355160831⟩,⟨27,21,11,10353355162729⟩]
private theorem at3217663 : Packed 3217663 :=
  packed_of_table table3217663 (by decide +kernel) ⟨p10353355181549,p10353355181123,p10353355174751,p10353355181537,p10353355180559,p10353355180183,p10353355160831,p10353355162729,True.intro⟩ (by decide +kernel)

theorem span3217663 {m : ℕ} (lo : 3217663 ≤ m) (hi : m < 3217673) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217663
  · simpa only [same] using at3217663
  · exact False.elim (no_prime_in_gap (start:=3217664) (ds:=[2,3,2,47,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217673 : List Entry := [⟨2,11,4,10353419534833⟩,⟨3,9,5,10353419534873⟩,⟨11,10,3,10353419534881⟩,⟨27,13,6,10353419534659⟩,⟨2,7,8,10353419534477⟩,⟨3,14,9,10353419533399⟩,⟨11,18,10,10353419529331⟩,⟨27,21,2,10353419524009⟩]
private theorem at3217673 : Packed 3217673 :=
  packed_of_table table3217673 (by decide +kernel) ⟨p10353419534833,p10353419534873,p10353419534881,p10353419534659,p10353419534477,p10353419533399,p10353419529331,p10353419524009,True.intro⟩ (by decide +kernel)

theorem span3217673 {m : ℕ} (lo : 3217673 ≤ m) (hi : m < 3217681) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217673
  · simpa only [same] using at3217673
  · exact False.elim (no_prime_in_gap (start:=3217674) (ds:=[2,5,2,3,2,229,2]) (by decide +kernel) (by omega) hi prime)

private def table3217681 : List Entry := [⟨2,8,5,10353471017717⟩,⟨3,11,6,10353471017611⟩,⟨11,12,7,10353471017459⟩,⟨27,22,3,10353471000073⟩,⟨2,2,8,10353471017321⟩,⟨3,17,9,10353471015011⟩,⟨11,24,11,10353470963483⟩,⟨27,5,12,10353470997047⟩]
private theorem at3217681 : Packed 3217681 :=
  packed_of_table table3217681 (by decide +kernel) ⟨p10353471017717,p10353471017611,p10353471017459,p10353471000073,p10353471017321,p10353471015011,p10353470963483,p10353470997047,True.intro⟩ (by decide +kernel)

theorem span3217681 {m : ℕ} (lo : 3217681 ≤ m) (hi : m < 3217693) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217681
  · simpa only [same] using at3217681
  · exact False.elim (no_prime_in_gap (start:=3217682) (ds:=[2,3,2,5,2,11,2,3,2,503,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
