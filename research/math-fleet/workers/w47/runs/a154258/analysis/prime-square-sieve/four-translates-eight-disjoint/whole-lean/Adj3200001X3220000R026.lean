import AdjacentEightKernel
import Adj3200001X3220000P225
import Adj3200001X3220000P226

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203573 : List Entry := [⟨2,10,4,10262879966267⟩,⟨3,11,3,10262879966239⟩,⟨11,15,11,10262879957809⟩,⟨27,8,12,10262879945599⟩,⟨2,7,10,10262879963293⟩,⟨3,13,9,10262879964943⟩,⟨11,21,8,10262879954953⟩,⟨27,18,13,10262879909483⟩]
private theorem at3203573 : Packed 3203573 :=
  packed_of_table table3203573 (by decide +kernel) ⟨p10262879966267,p10262879966239,p10262879957809,p10262879945599,p10262879963293,p10262879964943,p10262879954953,p10262879909483,True.intro⟩ (by decide +kernel)

theorem span3203573 {m : ℕ} (lo : 3203573 ≤ m) (hi : m < 3203579) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203573
  · simpa only [same] using at3203573
  · exact False.elim (no_prime_in_gap (start:=3203574) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203579 : List Entry := [⟨2,10,4,10262918409179⟩,⟨3,3,8,10262918408801⟩,⟨11,11,12,10262918388427⟩,⟨27,2,6,10262918409203⟩,⟨2,16,5,10262918408231⟩,⟨3,18,11,10262918398739⟩,⟨11,9,13,10262918354929⟩,⟨27,15,7,10262918408489⟩]
private theorem at3203579 : Packed 3203579 :=
  packed_of_table table3203579 (by decide +kernel) ⟨p10262918409179,p10262918408801,p10262918388427,p10262918409203,p10262918408231,p10262918398739,p10262918354929,p10262918408489,True.intro⟩ (by decide +kernel)

theorem span3203579 {m : ℕ} (lo : 3203579 ≤ m) (hi : m < 3203581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203579
  · simpa only [same] using at3203579
  · exact False.elim (no_prime_in_gap (start:=3203580) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203581 : List Entry := [⟨2,7,13,10262931169261⟩,⟨3,6,4,10262931223547⟩,⟨11,9,5,10262931223513⟩,⟨27,10,6,10262931223469⟩,⟨2,28,11,10262930897831⟩,⟨3,11,3,10262931223471⟩,⟨11,4,9,10262931222413⟩,⟨27,18,2,10262931221003⟩]
private theorem at3203581 : Packed 3203581 :=
  packed_of_table table3203581 (by decide +kernel) ⟨p10262931169261,p10262931223547,p10262931223513,p10262931223469,p10262930897831,p10262931223471,p10262931222413,p10262931221003,True.intro⟩ (by decide +kernel)

theorem span3203581 {m : ℕ} (lo : 3203581 ≤ m) (hi : m < 3203593) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203581
  · simpa only [same] using at3203581
  · exact False.elim (no_prime_in_gap (start:=3203582) (ds:=[2,3,2,5,2,631,2,3,2,71,2]) (by decide +kernel) (by omega) hi prime)

private def table3203593 : List Entry := [⟨2,5,4,10263008109637⟩,⟨3,6,5,10263008109619⟩,⟨11,19,12,10263008084743⟩,⟨27,13,3,10263008109439⟩,⟨2,2,8,10263008109209⟩,⟨3,11,6,10263008109499⟩,⟨11,24,2,10263008063291⟩,⟨27,15,10,10263008106041⟩]
private theorem at3203593 : Packed 3203593 :=
  packed_of_table table3203593 (by decide +kernel) ⟨p10263008109637,p10263008109619,p10263008084743,p10263008109439,p10263008109209,p10263008109499,p10263008063291,p10263008106041,True.intro⟩ (by decide +kernel)

theorem span3203593 {m : ℕ} (lo : 3203593 ≤ m) (hi : m < 3203621) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203593
  · simpa only [same] using at3203593
  · exact False.elim (no_prime_in_gap (start:=3203594) (ds:=[2,3,2,983,2,7,2,3,2,13,2,5,2,3,2,19,2,311,2,3,2,5,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203621 : List Entry := [⟨2,10,2,10263187511587⟩,⟨3,2,6,10263187511579⟩,⟨11,12,5,10263187511483⟩,⟨27,13,3,10263187511431⟩,⟨2,5,8,10263187511197⟩,⟨3,3,11,10263187503721⟩,⟨11,4,9,10263187510493⟩,⟨27,15,10,10263187508033⟩]
private theorem at3203621 : Packed 3203621 :=
  packed_of_table table3203621 (by decide +kernel) ⟨p10263187511587,p10263187511579,p10263187511483,p10263187511431,p10263187511197,p10263187503721,p10263187510493,p10263187508033,True.intro⟩ (by decide +kernel)

theorem span3203621 {m : ℕ} (lo : 3203621 ≤ m) (hi : m < 3203639) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203621
  · simpa only [same] using at3203621
  · exact False.elim (no_prime_in_gap (start:=3203622) (ds:=[2,431,2,3,2,7,2,11,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203639 : List Entry := [⟨2,2,4,10263302842313⟩,⟨3,3,5,10263302842297⟩,⟨11,15,10,10263302838697⟩,⟨27,6,7,10263302842171⟩,⟨2,4,11,10263302834399⟩,⟨3,13,3,10263302842087⟩,⟨11,9,13,10263302788009⟩,⟨27,14,6,10263302841907⟩]
private theorem at3203639 : Packed 3203639 :=
  packed_of_table table3203639 (by decide +kernel) ⟨p10263302842313,p10263302842297,p10263302838697,p10263302842171,p10263302834399,p10263302842087,p10263302788009,p10263302841907,True.intro⟩ (by decide +kernel)

theorem span3203639 {m : ℕ} (lo : 3203639 ≤ m) (hi : m < 3203653) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203639
  · simpa only [same] using at3203639
  · exact False.elim (no_prime_in_gap (start:=3203640) (ds:=[2,7,2,3,2,5,2,19,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3203653 : List Entry := [⟨2,10,4,10263392544347⟩,⟨3,15,5,10263392543777⟩,⟨11,3,8,10263392543977⟩,⟨27,5,6,10263392544367⟩,⟨2,17,11,10263392534893⟩,⟨3,11,9,10263392543167⟩,⟨11,12,10,10263392541251⟩,⟨27,9,7,10263392544233⟩]
private theorem at3203653 : Packed 3203653 :=
  packed_of_table table3203653 (by decide +kernel) ⟨p10263392544347,p10263392543777,p10263392543977,p10263392544367,p10263392534893,p10263392543167,p10263392541251,p10263392544233,True.intro⟩ (by decide +kernel)

theorem span3203653 {m : ℕ} (lo : 3203653 ≤ m) (hi : m < 3203657) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203653
  · simpa only [same] using at3203653
  · exact False.elim (no_prime_in_gap (start:=3203654) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203657 : List Entry := [⟨2,4,2,10263418173647⟩,⟨3,15,10,10263418170017⟩,⟨11,20,6,10263418166831⟩,⟨27,12,8,10263418173091⟩,⟨2,5,4,10263418173637⟩,⟨3,9,11,10263418165697⟩,⟨11,23,3,10263418144999⟩,⟨27,11,9,10263418172431⟩]
private theorem at3203657 : Packed 3203657 :=
  packed_of_table table3203657 (by decide +kernel) ⟨p10263418173647,p10263418170017,p10263418166831,p10263418173091,p10263418173637,p10263418165697,p10263418144999,p10263418172431,True.intro⟩ (by decide +kernel)

theorem span3203657 {m : ℕ} (lo : 3203657 ≤ m) (hi : m < 3203677) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203657
  · simpa only [same] using at3203657
  · exact False.elim (no_prime_in_gap (start:=3203658) (ds:=[2,29,2,3,2,113,2,5,2,3,2,7,2,967,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203677 : List Entry := [⟨2,7,4,10263546320309⟩,⟨3,6,5,10263546320299⟩,⟨11,10,3,10263546320281⟩,⟨27,18,2,10263546317771⟩,⟨2,14,8,10263546319513⟩,⟨3,23,6,10263546291611⟩,⟨11,20,9,10263546312419⟩,⟨27,3,10,10263546317329⟩]
private theorem at3203677 : Packed 3203677 :=
  packed_of_table table3203677 (by decide +kernel) ⟨p10263546320309,p10263546320299,p10263546320281,p10263546317771,p10263546319513,p10263546291611,p10263546312419,p10263546317329,True.intro⟩ (by decide +kernel)

theorem span3203677 {m : ℕ} (lo : 3203677 ≤ m) (hi : m < 3203689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203677
  · simpa only [same] using at3203677
  · exact False.elim (no_prime_in_gap (start:=3203678) (ds:=[2,3,2,13,2,7,2,3,2,79,2]) (by decide +kernel) (by omega) hi prime)

private def table3203689 : List Entry := [⟨2,8,7,10263623208533⟩,⟨3,13,6,10263623208427⟩,⟨11,9,11,10263623200777⟩,⟨27,6,8,10263623208299⟩,⟨2,4,13,10263623154431⟩,⟨3,21,4,10263623197769⟩,⟨11,2,15,10263622836631⟩,⟨27,22,9,10263623189881⟩]
private theorem at3203689 : Packed 3203689 :=
  packed_of_table table3203689 (by decide +kernel) ⟨p10263623208533,p10263623208427,p10263623200777,p10263623208299,p10263623154431,p10263623197769,p10263622836631,p10263623189881,True.intro⟩ (by decide +kernel)

theorem span3203689 {m : ℕ} (lo : 3203689 ≤ m) (hi : m < 3203729) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203689
  · simpa only [same] using at3203689
  · exact False.elim (no_prime_in_gap (start:=3203690) (ds:=[2,3,2,23,2,5,2,3,2,41,2,17,2,3,2,5,2,13,2,3,2,7,2,1187,2,3,2,11,2,37,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
