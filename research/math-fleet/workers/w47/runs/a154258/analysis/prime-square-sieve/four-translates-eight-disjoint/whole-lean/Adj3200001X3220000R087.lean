import AdjacentEightKernel
import Adj3200001X3220000P276
import Adj3200001X3220000P277

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212581 : List Entry := [⟨2,11,8,10320676681033⟩,⟨3,3,5,10320676681537⟩,⟨11,16,9,10320676679429⟩,⟨27,10,3,10320676681529⟩,⟨2,19,4,10320676677373⟩,⟨3,6,7,10320676681387⟩,⟨11,9,10,10320676678513⟩,⟨27,13,6,10320676681291⟩]
private theorem at3212581 : Packed 3212581 :=
  packed_of_table table3212581 (by decide +kernel) ⟨p10320676681033,p10320676681537,p10320676679429,p10320676681529,p10320676677373,p10320676681387,p10320676678513,p10320676681291,True.intro⟩ (by decide +kernel)

theorem span3212581 {m : ℕ} (lo : 3212581 ≤ m) (hi : m < 3212593) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212581
  · simpa only [same] using at3212581
  · exact False.elim (no_prime_in_gap (start:=3212582) (ds:=[2,3,2,5,2,7,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3212593 : List Entry := [⟨2,4,2,10320753783647⟩,⟨3,11,6,10320753783499⟩,⟨11,15,7,10320753782881⟩,⟨27,6,11,10320753775747⟩,⟨2,13,4,10320753783409⟩,⟨3,9,10,10320753780593⟩,⟨11,8,9,10320753782483⟩,⟨27,14,12,10320753762563⟩]
private theorem at3212593 : Packed 3212593 :=
  packed_of_table table3212593 (by decide +kernel) ⟨p10320753783647,p10320753783499,p10320753782881,p10320753775747,p10320753783409,p10320753780593,p10320753782483,p10320753762563,True.intro⟩ (by decide +kernel)

theorem span3212593 {m : ℕ} (lo : 3212593 ≤ m) (hi : m < 3212597) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212593
  · simpa only [same] using at3212593
  · exact False.elim (no_prime_in_gap (start:=3212594) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212597 : List Entry := [⟨2,5,4,10320779484397⟩,⟨3,15,7,10320779483633⟩,⟨11,20,9,10320779476499⟩,⟨27,2,6,10320779484371⟩,⟨2,14,8,10320779483593⟩,⟨3,19,3,10320779480227⟩,⟨11,7,12,10320779463671⟩,⟨27,9,11,10320779476481⟩]
private theorem at3212597 : Packed 3212597 :=
  packed_of_table table3212597 (by decide +kernel) ⟨p10320779484397,p10320779483633,p10320779476499,p10320779484371,p10320779483593,p10320779480227,p10320779463671,p10320779476481,True.intro⟩ (by decide +kernel)

theorem span3212597 {m : ℕ} (lo : 3212597 ≤ m) (hi : m < 3212603) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212597
  · simpa only [same] using at3212597
  · exact False.elim (no_prime_in_gap (start:=3212598) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212603 : List Entry := [⟨2,17,2,10320818034013⟩,⟨3,15,10,10320818031977⟩,⟨11,9,7,10320818035417⟩,⟨27,7,9,10320818034467⟩,⟨2,8,11,10320818027669⟩,⟨3,19,6,10320818031367⟩,⟨11,21,8,10320818024233⟩,⟨27,18,13,10320817978763⟩]
private theorem at3212603 : Packed 3212603 :=
  packed_of_table table3212603 (by decide +kernel) ⟨p10320818034013,p10320818031977,p10320818035417,p10320818034467,p10320818027669,p10320818031367,p10320818024233,p10320817978763,True.intro⟩ (by decide +kernel)

theorem span3212603 {m : ℕ} (lo : 3212603 ≤ m) (hi : m < 3212611) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212603
  · simpa only [same] using at3212603
  · exact False.elim (no_prime_in_gap (start:=3212604) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3212611 : List Entry := [⟨2,5,8,10320869436877⟩,⟨3,11,9,10320869436079⟩,⟨11,10,6,10320869437213⟩,⟨27,18,2,10320869434763⟩,⟨2,2,10,10320869434297⟩,⟨3,8,12,10320869416567⟩,⟨11,24,11,10320869383043⟩,⟨27,21,13,10320869372113⟩]
private theorem at3212611 : Packed 3212611 :=
  packed_of_table table3212611 (by decide +kernel) ⟨p10320869436877,p10320869436079,p10320869437213,p10320869434763,p10320869434297,p10320869416567,p10320869383043,p10320869372113,True.intro⟩ (by decide +kernel)

theorem span3212611 {m : ℕ} (lo : 3212611 ≤ m) (hi : m < 3212639) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212611
  · simpa only [same] using at3212611
  · exact False.elim (no_prime_in_gap (start:=3212612) (ds:=[2,3,2,5,2,23,2,3,2,337,2,31,2,3,2,11,2,7,2,3,2,89,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212639 : List Entry := [⟨2,10,10,10321049341243⟩,⟨3,11,6,10321049344171⟩,⟨11,15,2,10321049343721⟩,⟨27,2,9,10321049343191⟩,⟨2,22,4,10321049326603⟩,⟨3,12,8,10321049343739⟩,⟨11,17,3,10321049342731⟩,⟨27,9,11,10321049336393⟩]
private theorem at3212639 : Packed 3212639 :=
  packed_of_table table3212639 (by decide +kernel) ⟨p10321049341243,p10321049344171,p10321049343721,p10321049343191,p10321049326603,p10321049343739,p10321049342731,p10321049336393,True.intro⟩ (by decide +kernel)

theorem span3212639 {m : ℕ} (lo : 3212639 ≤ m) (hi : m < 3212647) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212639
  · simpa only [same] using at3212639
  · exact False.elim (no_prime_in_gap (start:=3212640) (ds:=[2,229,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212647 : List Entry := [⟨2,10,5,10321100746531⟩,⟨3,11,3,10321100746519⟩,⟨11,17,6,10321100744959⟩,⟨27,9,7,10321100746433⟩,⟨2,16,10,10321100742599⟩,⟨3,6,8,10321100746163⟩,⟨11,8,15,10321100374499⟩,⟨27,13,9,10321100745247⟩]
private theorem at3212647 : Packed 3212647 :=
  packed_of_table table3212647 (by decide +kernel) ⟨p10321100746531,p10321100746519,p10321100744959,p10321100746433,p10321100742599,p10321100746163,p10321100374499,p10321100745247,True.intro⟩ (by decide +kernel)

theorem span3212647 {m : ℕ} (lo : 3212647 ≤ m) (hi : m < 3212689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212647
  · simpa only [same] using at3212647
  · exact False.elim (no_prime_in_gap (start:=3212648) (ds:=[2,3,2,13,2,19,2,3,2,7,2,43,2,3,2,23,2,5,2,3,2,1297,2,7,2,3,2,5,2,13,2,3,2,83,2,701,2,3,2,61,2]) (by decide +kernel) (by omega) hi prime)

private def table3212689 : List Entry := [⟨2,2,7,10321370610553⟩,⟨3,11,3,10321370610631⟩,⟨11,9,5,10321370610673⟩,⟨27,5,9,10321370609587⟩,⟨2,23,4,10321370582057⟩,⟨3,14,6,10321370610283⟩,⟨11,10,12,10321370589941⟩,⟨27,21,8,10321370599361⟩]
private theorem at3212689 : Packed 3212689 :=
  packed_of_table table3212689 (by decide +kernel) ⟨p10321370610553,p10321370610631,p10321370610673,p10321370609587,p10321370582057,p10321370610283,p10321370589941,p10321370599361,True.intro⟩ (by decide +kernel)

theorem span3212689 {m : ℕ} (lo : 3212689 ≤ m) (hi : m < 3212723) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212689
  · simpa only [same] using at3212689
  · exact False.elim (no_prime_in_gap (start:=3212690) (ds:=[2,3,2,11,2,5,2,3,2,7,2,53,2,3,2,5,2,29,2,3,2,17,2,7,2,3,2,67,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212723 : List Entry := [⟨2,2,7,10321589074561⟩,⟨3,9,5,10321589074673⟩,⟨11,10,3,10321589074681⟩,⟨27,6,10,10321589071723⟩,⟨2,19,8,10321589070109⟩,⟨3,13,9,10321589073343⟩,⟨11,23,6,10321589046019⟩,⟨27,14,15,10321588702279⟩]
private theorem at3212723 : Packed 3212723 :=
  packed_of_table table3212723 (by decide +kernel) ⟨p10321589074561,p10321589074673,p10321589074681,p10321589071723,p10321589070109,p10321589073343,p10321589046019,p10321588702279,True.intro⟩ (by decide +kernel)

theorem span3212723 {m : ℕ} (lo : 3212723 ≤ m) (hi : m < 3212743) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212723
  · simpa only [same] using at3212723
  · exact False.elim (no_prime_in_gap (start:=3212724) (ds:=[2,5,2,3,2,13,2,227,2,3,2,5,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3212743 : List Entry := [⟨2,8,7,10321717583861⟩,⟨3,15,10,10321717580417⟩,⟨11,16,3,10321717583069⟩,⟨27,5,6,10321717584007⟩,⟨2,11,8,10321717583521⟩,⟨3,14,12,10321717562939⟩,⟨11,18,5,10321717581451⟩,⟨27,7,9,10321717582907⟩]
private theorem at3212743 : Packed 3212743 :=
  packed_of_table table3212743 (by decide +kernel) ⟨p10321717583861,p10321717580417,p10321717583069,p10321717584007,p10321717583521,p10321717562939,p10321717581451,p10321717582907,True.intro⟩ (by decide +kernel)

theorem span3212743 {m : ℕ} (lo : 3212743 ≤ m) (hi : m < 3212753) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212743
  · simpa only [same] using at3212743
  · exact False.elim (no_prime_in_gap (start:=3212744) (ds:=[2,3,2,31,2,1193,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
