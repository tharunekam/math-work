import AdjacentEightKernel
import Adj3200001X3220000P222
import Adj3200001X3220000P223

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203009 : List Entry := [⟨2,10,7,10259266653859⟩,⟨3,2,9,10259266652927⟩,⟨11,9,8,10259266653617⟩,⟨27,19,12,10259266629191⟩,⟨2,17,10,10259266649461⟩,⟨3,6,14,10259266511947⟩,⟨11,16,3,10259266653101⟩,⟨27,21,13,10259266588873⟩]
private theorem at3203009 : Packed 3203009 :=
  packed_of_table table3203009 (by decide +kernel) ⟨p10259266653859,p10259266652927,p10259266653617,p10259266629191,p10259266649461,p10259266511947,p10259266653101,p10259266588873,True.intro⟩ (by decide +kernel)

theorem span3203009 {m : ℕ} (lo : 3203009 ≤ m) (hi : m < 3203017) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203009
  · simpa only [same] using at3203009
  · exact False.elim (no_prime_in_gap (start:=3203010) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203017 : List Entry := [⟨2,13,4,10259317902049⟩,⟨3,11,3,10259317902199⟩,⟨11,10,6,10259317902181⟩,⟨27,6,10,10259317899283⟩,⟨2,2,8,10259317901849⟩,⟨3,18,2,10259317899707⟩,⟨11,5,12,10259317881559⟩,⟨27,3,11,10259317894393⟩]
private theorem at3203017 : Packed 3203017 :=
  packed_of_table table3203017 (by decide +kernel) ⟨p10259317902049,p10259317902199,p10259317902181,p10259317899283,p10259317901849,p10259317899707,p10259317881559,p10259317894393,True.intro⟩ (by decide +kernel)

theorem span3203017 {m : ℕ} (lo : 3203017 ≤ m) (hi : m < 3203041) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203017
  · simpa only [same] using at3203017
  · exact False.elim (no_prime_in_gap (start:=3203018) (ds:=[2,3,2,17,2,71,2,3,2,43,2,383,2,3,2,953,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3203041 : List Entry := [⟨2,5,4,10259471647669⟩,⟨3,16,12,10259471625961⟩,⟨11,15,5,10259471647057⟩,⟨27,7,6,10259471647631⟩,⟨2,8,2,10259471647661⟩,⟨3,6,13,10259471593387⟩,⟨11,10,9,10259471646481⟩,⟨27,18,10,10259471642099⟩]
private theorem at3203041 : Packed 3203041 :=
  packed_of_table table3203041 (by decide +kernel) ⟨p10259471647669,p10259471625961,p10259471647057,p10259471647631,p10259471647661,p10259471593387,p10259471646481,p10259471642099,True.intro⟩ (by decide +kernel)

theorem span3203041 {m : ℕ} (lo : 3203041 ≤ m) (hi : m < 3203047) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203041
  · simpa only [same] using at3203041
  · exact False.elim (no_prime_in_gap (start:=3203042) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203047 : List Entry := [⟨2,7,4,10259510084189⟩,⟨3,10,6,10259510084093⟩,⟨11,15,2,10259510083609⟩,⟨27,13,9,10259510082847⟩,⟨2,2,8,10259510083769⟩,⟨3,17,3,10259510082611⟩,⟨11,18,10,10259510078611⟩,⟨27,6,11,10259510076307⟩]
private theorem at3203047 : Packed 3203047 :=
  packed_of_table table3203047 (by decide +kernel) ⟨p10259510084189,p10259510084093,p10259510083609,p10259510082847,p10259510083769,p10259510082611,p10259510078611,p10259510076307,True.intro⟩ (by decide +kernel)

theorem span3203047 {m : ℕ} (lo : 3203047 ≤ m) (hi : m < 3203059) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203047
  · simpa only [same] using at3203047
  · exact False.elim (no_prime_in_gap (start:=3203048) (ds:=[2,3,2,59,2,7,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3203059 : List Entry := [⟨2,5,4,10259586957469⟩,⟨3,7,3,10259586957467⟩,⟨11,15,8,10259586956441⟩,⟨27,9,5,10259586957449⟩,⟨2,8,7,10259586957293⟩,⟨3,11,9,10259586956239⟩,⟨11,18,10,10259586951883⟩,⟨27,22,6,10259586939733⟩]
private theorem at3203059 : Packed 3203059 :=
  packed_of_table table3203059 (by decide +kernel) ⟨p10259586957469,p10259586957467,p10259586956441,p10259586957449,p10259586957293,p10259586956239,p10259586951883,p10259586939733,True.intro⟩ (by decide +kernel)

theorem span3203059 {m : ℕ} (lo : 3203059 ≤ m) (hi : m < 3203063) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203059
  · simpa only [same] using at3203059
  · exact False.elim (no_prime_in_gap (start:=3203060) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203063 : List Entry := [⟨2,11,8,10259612581441⟩,⟨3,7,9,10259612580803⟩,⟨11,15,2,10259612581369⟩,⟨27,5,6,10259612581927⟩,⟨2,26,4,10259612460569⟩,⟨3,21,5,10259612571001⟩,⟨11,14,12,10259612560867⟩,⟨27,9,11,10259612574041⟩]
private theorem at3203063 : Packed 3203063 :=
  packed_of_table table3203063 (by decide +kernel) ⟨p10259612581441,p10259612580803,p10259612581369,p10259612581927,p10259612460569,p10259612571001,p10259612560867,p10259612574041,True.intro⟩ (by decide +kernel)

theorem span3203063 {m : ℕ} (lo : 3203063 ≤ m) (hi : m < 3203071) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203063
  · simpa only [same] using at3203063
  · exact False.elim (no_prime_in_gap (start:=3203064) (ds:=[2,5,2,3,2,67,2]) (by decide +kernel) (by omega) hi prime)

private def table3203071 : List Entry := [⟨2,7,8,10259663830589⟩,⟨3,2,6,10259663830979⟩,⟨11,10,3,10259663830993⟩,⟨27,9,10,10259663828009⟩,⟨2,17,5,10259663829421⟩,⟨3,14,9,10259663829511⟩,⟨11,15,4,10259663830433⟩,⟨27,18,11,10259663820563⟩]
private theorem at3203071 : Packed 3203071 :=
  packed_of_table table3203071 (by decide +kernel) ⟨p10259663830589,p10259663830979,p10259663830993,p10259663828009,p10259663829421,p10259663829511,p10259663830433,p10259663820563,True.intro⟩ (by decide +kernel)

theorem span3203071 {m : ℕ} (lo : 3203071 ≤ m) (hi : m < 3203093) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203071
  · simpa only [same] using at3203071
  · exact False.elim (no_prime_in_gap (start:=3203072) (ds:=[2,3,2,5,2,19,2,3,2,7,2,13,2,3,2,331,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203093 : List Entry := [⟨2,2,8,10259804766209⟩,⟨3,6,5,10259804766619⟩,⟨11,12,10,10259804763491⟩,⟨27,15,7,10259804765897⟩,⟨2,17,2,10259804765053⟩,⟨3,11,6,10259804766499⟩,⟨11,20,3,10259804759891⟩,⟨27,14,9,10259804765143⟩]
private theorem at3203093 : Packed 3203093 :=
  packed_of_table table3203093 (by decide +kernel) ⟨p10259804766209,p10259804766619,p10259804763491,p10259804765897,p10259804765053,p10259804766499,p10259804759891,p10259804765143,True.intro⟩ (by decide +kernel)

theorem span3203093 {m : ℕ} (lo : 3203093 ≤ m) (hi : m < 3203099) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203093
  · simpa only [same] using at3203093
  · exact False.elim (no_prime_in_gap (start:=3203094) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203099 : List Entry := [⟨2,10,2,10259843203747⟩,⟨3,6,7,10259843203627⟩,⟨11,3,8,10259843203369⟩,⟨27,5,6,10259843203759⟩,⟨2,20,11,10259843189117⟩,⟨3,21,4,10259843192849⟩,⟨11,15,5,10259843203177⟩,⟨27,17,3,10259843202227⟩]
private theorem at3203099 : Packed 3203099 :=
  packed_of_table table3203099 (by decide +kernel) ⟨p10259843203747,p10259843203627,p10259843203369,p10259843203759,p10259843189117,p10259843192849,p10259843203177,p10259843202227,True.intro⟩ (by decide +kernel)

theorem span3203099 {m : ℕ} (lo : 3203099 ≤ m) (hi : m < 3203107) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203099
  · simpa only [same] using at3203099
  · exact False.elim (no_prime_in_gap (start:=3203100) (ds:=[2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203107 : List Entry := [⟨2,5,4,10259894453437⟩,⟨3,19,3,10259894449267⟩,⟨11,15,7,10259894452681⟩,⟨27,7,9,10259894452307⟩,⟨2,16,2,10259894452463⟩,⟨3,18,10,10259894447843⟩,⟨11,24,13,10259894352803⟩,⟨27,13,12,10259894432507⟩]
private theorem at3203107 : Packed 3203107 :=
  packed_of_table table3203107 (by decide +kernel) ⟨p10259894453437,p10259894449267,p10259894452681,p10259894452307,p10259894452463,p10259894447843,p10259894352803,p10259894432507,True.intro⟩ (by decide +kernel)

theorem span3203107 {m : ℕ} (lo : 3203107 ≤ m) (hi : m < 3203111) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203107
  · simpa only [same] using at3203107
  · exact False.elim (no_prime_in_gap (start:=3203108) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
