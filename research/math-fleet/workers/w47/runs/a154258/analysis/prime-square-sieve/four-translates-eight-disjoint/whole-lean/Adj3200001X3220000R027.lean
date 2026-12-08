import AdjacentEightKernel
import Adj3200001X3220000P226
import Adj3200001X3220000P227

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203729 : List Entry := [⟨2,10,8,10263879504947⟩,⟨3,6,4,10263879505427⟩,⟨11,12,2,10263879505307⟩,⟨27,18,10,10263879499859⟩,⟨2,4,11,10263879497519⟩,⟨3,14,6,10263879505003⟩,⟨11,15,7,10263879504673⟩,⟨27,22,3,10263879487753⟩]
private theorem at3203729 : Packed 3203729 :=
  packed_of_table table3203729 (by decide +kernel) ⟨p10263879504947,p10263879505427,p10263879505307,p10263879499859,p10263879497519,p10263879505003,p10263879504673,p10263879487753,True.intro⟩ (by decide +kernel)

theorem span3203729 {m : ℕ} (lo : 3203729 ≤ m) (hi : m < 3203731) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203729
  · simpa only [same] using at3203729
  · exact False.elim (no_prime_in_gap (start:=3203730) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203731 : List Entry := [⟨2,10,2,10263892320307⟩,⟨3,6,4,10263892320347⟩,⟨11,8,6,10263892320287⟩,⟨27,9,5,10263892320329⟩,⟨2,7,8,10263892319909⟩,⟨3,13,3,10263892320127⟩,⟨11,11,12,10263892299547⟩,⟨27,18,11,10263892309883⟩]
private theorem at3203731 : Packed 3203731 :=
  packed_of_table table3203731 (by decide +kernel) ⟨p10263892320307,p10263892320347,p10263892320287,p10263892320329,p10263892319909,p10263892320127,p10263892299547,p10263892309883,True.intro⟩ (by decide +kernel)

theorem span3203731 {m : ℕ} (lo : 3203731 ≤ m) (hi : m < 3203737) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203731
  · simpa only [same] using at3203731
  · exact False.elim (no_prime_in_gap (start:=3203732) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203737 : List Entry := [⟨2,7,4,10263930765149⟩,⟨3,2,6,10263930765107⟩,⟨11,17,3,10263930763579⟩,⟨27,8,12,10263930744439⟩,⟨2,13,8,10263930764497⟩,⟨3,15,2,10263930764561⟩,⟨11,12,10,10263930762011⟩,⟨27,27,5,10263930568753⟩]
private theorem at3203737 : Packed 3203737 :=
  packed_of_table table3203737 (by decide +kernel) ⟨p10263930765149,p10263930765107,p10263930763579,p10263930744439,p10263930764497,p10263930764561,p10263930762011,p10263930568753,True.intro⟩ (by decide +kernel)

theorem span3203737 {m : ℕ} (lo : 3203737 ≤ m) (hi : m < 3203741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203737
  · simpa only [same] using at3203737
  · exact False.elim (no_prime_in_gap (start:=3203738) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203741 : List Entry := [⟨2,2,5,10263956395057⟩,⟨3,13,6,10263956394787⟩,⟨11,15,4,10263956394473⟩,⟨27,11,9,10263956393863⟩,⟨2,7,11,10263956387149⟩,⟨3,12,8,10263956394499⟩,⟨11,17,3,10263956393491⟩,⟨27,21,13,10263956329873⟩]
private theorem at3203741 : Packed 3203741 :=
  packed_of_table table3203741 (by decide +kernel) ⟨p10263956395057,p10263956394787,p10263956394473,p10263956393863,p10263956387149,p10263956394499,p10263956393491,p10263956329873,True.intro⟩ (by decide +kernel)

theorem span3203741 {m : ℕ} (lo : 3203741 ≤ m) (hi : m < 3203743) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203741
  · simpa only [same] using at3203741
  · exact False.elim (no_prime_in_gap (start:=3203742) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203743 : List Entry := [⟨2,10,5,10263969209971⟩,⟨3,3,7,10263969209881⟩,⟨11,6,4,10263969210043⟩,⟨27,21,11,10263969191209⟩,⟨2,16,2,10263969209063⟩,⟨3,17,6,10263969208391⟩,⟨11,15,8,10263969209009⟩,⟨27,11,12,10263969189251⟩]
private theorem at3203743 : Packed 3203743 :=
  packed_of_table table3203743 (by decide +kernel) ⟨p10263969209971,p10263969209881,p10263969210043,p10263969191209,p10263969209063,p10263969208391,p10263969209009,p10263969189251,True.intro⟩ (by decide +kernel)

theorem span3203743 {m : ℕ} (lo : 3203743 ≤ m) (hi : m < 3203747) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203743
  · simpa only [same] using at3203743
  · exact False.elim (no_prime_in_gap (start:=3203744) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203747 : List Entry := [⟨2,4,2,10263994840007⟩,⟨3,9,5,10263994839953⟩,⟨11,15,8,10263994838969⟩,⟨27,6,11,10263994832107⟩,⟨2,25,4,10263994764977⟩,⟨3,11,9,10263994838767⟩,⟨11,5,12,10263994819279⟩,⟨27,21,7,10263994828921⟩]
private theorem at3203747 : Packed 3203747 :=
  packed_of_table table3203747 (by decide +kernel) ⟨p10263994840007,p10263994839953,p10263994838969,p10263994832107,p10263994764977,p10263994838767,p10263994819279,p10263994828921,True.intro⟩ (by decide +kernel)

theorem span3203747 {m : ℕ} (lo : 3203747 ≤ m) (hi : m < 3203771) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203747
  · simpa only [same] using at3203747
  · exact False.elim (no_prime_in_gap (start:=3203748) (ds:=[2,331,2,3,2,7,2,5,2,3,2,13,2,11,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203771 : List Entry := [⟨2,2,4,10264148620433⟩,⟨3,3,7,10264148620273⟩,⟨11,6,8,10264148620003⟩,⟨27,13,6,10264148620171⟩,⟨2,8,10,10264148617397⟩,⟨3,15,2,10264148619833⟩,⟨11,4,9,10264148619293⟩,⟨27,18,5,10264148617859⟩]
private theorem at3203771 : Packed 3203771 :=
  packed_of_table table3203771 (by decide +kernel) ⟨p10264148620433,p10264148620273,p10264148620003,p10264148620171,p10264148617397,p10264148619833,p10264148619293,p10264148617859,True.intro⟩ (by decide +kernel)

theorem span3203771 {m : ℕ} (lo : 3203771 ≤ m) (hi : m < 3203773) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203771
  · simpa only [same] using at3203771
  · exact False.elim (no_prime_in_gap (start:=3203772) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203773 : List Entry := [⟨2,4,5,10264161435503⟩,⟨3,6,8,10264161435083⟩,⟨11,10,6,10264161435421⟩,⟨27,11,9,10264161434311⟩,⟨2,13,4,10264161435289⟩,⟨3,3,11,10264161427609⟩,⟨11,18,10,10264161429931⟩,⟨27,19,3,10264161431371⟩]
private theorem at3203773 : Packed 3203773 :=
  packed_of_table table3203773 (by decide +kernel) ⟨p10264161435503,p10264161435083,p10264161435421,p10264161434311,p10264161435289,p10264161427609,p10264161429931,p10264161431371,True.intro⟩ (by decide +kernel)

theorem span3203773 {m : ℕ} (lo : 3203773 ≤ m) (hi : m < 3203777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203773
  · simpa only [same] using at3203773
  · exact False.elim (no_prime_in_gap (start:=3203774) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203777 : List Entry := [⟨2,2,4,10264187065721⟩,⟨3,6,2,10264187065723⟩,⟨11,10,3,10264187065681⟩,⟨27,7,6,10264187065679⟩,⟨2,4,11,10264187057807⟩,⟨3,15,7,10264187064953⟩,⟨11,12,5,10264187065571⟩,⟨27,3,8,10264187065313⟩]
private theorem at3203777 : Packed 3203777 :=
  packed_of_table table3203777 (by decide +kernel) ⟨p10264187065721,p10264187065723,p10264187065681,p10264187065679,p10264187057807,p10264187064953,p10264187065571,p10264187065313,True.intro⟩ (by decide +kernel)

theorem span3203777 {m : ℕ} (lo : 3203777 ≤ m) (hi : m < 3203789) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203777
  · simpa only [same] using at3203777
  · exact False.elim (no_prime_in_gap (start:=3203778) (ds:=[2,547,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203789 : List Entry := [⟨2,8,5,10264263956477⟩,⟨3,6,7,10264263956347⟩,⟨11,16,3,10264263955541⟩,⟨27,21,13,10264263891313⟩,⟨2,7,8,10264263956069⟩,⟨3,2,9,10264263955367⟩,⟨11,20,6,10264263949703⟩,⟨27,27,2,10264263760129⟩]
private theorem at3203789 : Packed 3203789 :=
  packed_of_table table3203789 (by decide +kernel) ⟨p10264263956477,p10264263956347,p10264263955541,p10264263891313,p10264263956069,p10264263955367,p10264263949703,p10264263760129,True.intro⟩ (by decide +kernel)

theorem span3203789 {m : ℕ} (lo : 3203789 ≤ m) (hi : m < 3203807) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203789
  · simpa only [same] using at3203789
  · exact False.elim (no_prime_in_gap (start:=3203790) (ds:=[2,1579,2,3,2,5,2,53,2,3,2,43,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
