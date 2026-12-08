import AdjacentEightKernel
import Adj3200001X3220000P247
import Adj3200001X3220000P248

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207473 : List Entry := [⟨2,7,4,10287883045709⟩,⟨3,11,3,10287883045639⟩,⟨11,10,6,10287883045621⟩,⟨27,6,7,10287883045579⟩,⟨2,25,5,10287882970681⟩,⟨3,13,9,10287883044343⟩,⟨11,12,10,10287883042571⟩,⟨27,3,8,10287883045313⟩]
private theorem at3207473 : Packed 3207473 :=
  packed_of_table table3207473 (by decide +kernel) ⟨p10287883045709,p10287883045639,p10287883045621,p10287883045579,p10287882970681,p10287883044343,p10287883042571,p10287883045313,True.intro⟩ (by decide +kernel)

theorem span3207473 {m : ℕ} (lo : 3207473 ≤ m) (hi : m < 3207517) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207473
  · simpa only [same] using at3207473
  · exact False.elim (no_prime_in_gap (start:=3207474) (ds:=[2,5,2,3,2,11,2,1297,2,3,2,5,2,29,2,3,2,7,2,37,2,3,2,839,2,43,2,3,2,13,2,5,2,3,2,17,2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207517 : List Entry := [⟨2,11,8,10288165304761⟩,⟨3,17,6,10288165303631⟩,⟨11,9,5,10288165305241⟩,⟨27,12,4,10288165305163⟩,⟨2,7,10,10288165302253⟩,⟨3,19,3,10288165301107⟩,⟨11,20,9,10288165297379⟩,⟨27,15,7,10288165304537⟩]
private theorem at3207517 : Packed 3207517 :=
  packed_of_table table3207517 (by decide +kernel) ⟨p10288165304761,p10288165303631,p10288165305241,p10288165305163,p10288165302253,p10288165301107,p10288165297379,p10288165304537,True.intro⟩ (by decide +kernel)

theorem span3207517 {m : ℕ} (lo : 3207517 ≤ m) (hi : m < 3207527) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207517
  · simpa only [same] using at3207517
  · exact False.elim (no_prime_in_gap (start:=3207518) (ds:=[2,3,2,751,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207527 : List Entry := [⟨2,4,2,10288229455727⟩,⟨3,5,6,10288229455663⟩,⟨11,8,9,10288229454563⟩,⟨27,6,8,10288229455307⟩,⟨2,7,10,10288229452693⟩,⟨3,9,7,10288229455529⟩,⟨11,18,4,10288229453147⟩,⟨27,15,5,10288229455121⟩]
private theorem at3207527 : Packed 3207527 :=
  packed_of_table table3207527 (by decide +kernel) ⟨p10288229455727,p10288229455663,p10288229454563,p10288229455307,p10288229452693,p10288229455529,p10288229453147,p10288229455121,True.intro⟩ (by decide +kernel)

theorem span3207527 {m : ℕ} (lo : 3207527 ≤ m) (hi : m < 3207551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207527
  · simpa only [same] using at3207527
  · exact False.elim (no_prime_in_gap (start:=3207528) (ds:=[2,13,2,3,2,7,2,5,2,3,2,31,2,1237,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207551 : List Entry := [⟨2,5,4,10288383417589⟩,⟨3,3,10,10288383414577⟩,⟨11,9,7,10288383417409⟩,⟨27,13,6,10288383417331⟩,⟨2,2,8,10288383417161⟩,⟨3,19,3,10288383413419⟩,⟨11,16,9,10288383415469⟩,⟨27,18,2,10288383415043⟩]
private theorem at3207551 : Packed 3207551 :=
  packed_of_table table3207551 (by decide +kernel) ⟨p10288383417589,p10288383414577,p10288383417409,p10288383417331,p10288383417161,p10288383413419,p10288383415469,p10288383415043,True.intro⟩ (by decide +kernel)

theorem span3207551 {m : ℕ} (lo : 3207551 ≤ m) (hi : m < 3207571) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207551
  · simpa only [same] using at3207551
  · exact False.elim (no_prime_in_gap (start:=3207552) (ds:=[2,41,2,3,2,23,2,523,2,3,2,61,2,5,2,3,2,167,2]) (by decide +kernel) (by omega) hi prime)

private def table3207571 : List Entry := [⟨2,10,2,10288511719987⟩,⟨3,6,4,10288511720027⟩,⟨11,3,8,10288511719609⟩,⟨27,7,6,10288511719991⟩,⟨2,2,10,10288511717017⟩,⟨3,9,7,10288511719841⟩,⟨11,17,3,10288511718451⟩,⟨27,5,9,10288511718907⟩]
private theorem at3207571 : Packed 3207571 :=
  packed_of_table table3207571 (by decide +kernel) ⟨p10288511719987,p10288511720027,p10288511719609,p10288511719991,p10288511717017,p10288511719841,p10288511718451,p10288511718907,True.intro⟩ (by decide +kernel)

theorem span3207571 {m : ℕ} (lo : 3207571 ≤ m) (hi : m < 3207583) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207571
  · simpa only [same] using at3207571
  · exact False.elim (no_prime_in_gap (start:=3207572) (ds:=[2,3,2,5,2,17,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3207583 : List Entry := [⟨2,4,5,10288588701863⟩,⟨3,11,6,10288588701739⟩,⟨11,19,12,10288588676983⟩,⟨27,12,4,10288588701763⟩,⟨2,7,8,10288588701437⟩,⟨3,17,9,10288588699139⟩,⟨11,24,7,10288588655363⟩,⟨27,13,3,10288588701679⟩]
private theorem at3207583 : Packed 3207583 :=
  packed_of_table table3207583 (by decide +kernel) ⟨p10288588701863,p10288588701739,p10288588676983,p10288588701763,p10288588701437,p10288588699139,p10288588655363,p10288588701679,True.intro⟩ (by decide +kernel)

theorem span3207583 {m : ℕ} (lo : 3207583 ≤ m) (hi : m < 3207587) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207583
  · simpa only [same] using at3207583
  · exact False.elim (no_prime_in_gap (start:=3207584) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207587 : List Entry := [⟨2,4,2,10288614362567⟩,⟨3,9,5,10288614362513⟩,⟨11,12,10,10288614359411⟩,⟨27,5,6,10288614362527⟩,⟨2,7,4,10288614362549⟩,⟨3,15,7,10288614361793⟩,⟨11,13,12,10288614341611⟩,⟨27,22,3,10288614344881⟩]
private theorem at3207587 : Packed 3207587 :=
  packed_of_table table3207587 (by decide +kernel) ⟨p10288614362567,p10288614362513,p10288614359411,p10288614362527,p10288614362549,p10288614361793,p10288614341611,p10288614344881,True.intro⟩ (by decide +kernel)

theorem span3207587 {m : ℕ} (lo : 3207587 ≤ m) (hi : m < 3207623) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207587
  · simpa only [same] using at3207587
  · exact False.elim (no_prime_in_gap (start:=3207588) (ds:=[2,7,2,3,2,173,2,5,2,3,2,19,2,31,2,3,2,5,2,13,2,3,2,11,2,53,2,3,2,7,2,239,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207623 : List Entry := [⟨2,19,4,10288845305941⟩,⟨3,11,6,10288845309979⟩,⟨11,15,2,10288845309529⟩,⟨27,21,8,10288845298769⟩,⟨2,20,13,10288845249077⟩,⟨3,14,3,10288845309751⟩,⟨11,7,9,10288845308971⟩,⟨27,8,12,10288845289399⟩]
private theorem at3207623 : Packed 3207623 :=
  packed_of_table table3207623 (by decide +kernel) ⟨p10288845305941,p10288845309979,p10288845309529,p10288845298769,p10288845249077,p10288845309751,p10288845308971,p10288845289399,True.intro⟩ (by decide +kernel)

theorem span3207623 {m : ℕ} (lo : 3207623 ≤ m) (hi : m < 3207629) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207623
  · simpa only [same] using at3207623
  · exact False.elim (no_prime_in_gap (start:=3207624) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207629 : List Entry := [⟨2,7,4,10288883801621⟩,⟨3,2,6,10288883801579⟩,⟨11,8,3,10288883801627⟩,⟨27,21,2,10288883790721⟩,⟨2,20,11,10288883786957⟩,⟨3,16,12,10288883779921⟩,⟨11,9,5,10288883801593⟩,⟨27,15,13,10288883746769⟩]
private theorem at3207629 : Packed 3207629 :=
  packed_of_table table3207629 (by decide +kernel) ⟨p10288883801621,p10288883801579,p10288883801627,p10288883790721,p10288883786957,p10288883779921,p10288883801593,p10288883746769,True.intro⟩ (by decide +kernel)

theorem span3207629 {m : ℕ} (lo : 3207629 ≤ m) (hi : m < 3207643) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207629
  · simpa only [same] using at3207629
  · exact False.elim (no_prime_in_gap (start:=3207630) (ds:=[2,7,2,3,2,5,2,19,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3207643 : List Entry := [⟨2,7,4,10288973615429⟩,⟨3,5,3,10288973615443⟩,⟨11,10,6,10288973615341⟩,⟨27,15,5,10288973614841⟩,⟨2,2,7,10288973615281⟩,⟨3,3,11,10288973607529⟩,⟨11,21,8,10288973604073⟩,⟨27,14,9,10288973613943⟩]
private theorem at3207643 : Packed 3207643 :=
  packed_of_table table3207643 (by decide +kernel) ⟨p10288973615429,p10288973615443,p10288973615341,p10288973614841,p10288973615281,p10288973607529,p10288973604073,p10288973613943,True.intro⟩ (by decide +kernel)

theorem span3207643 {m : ℕ} (lo : 3207643 ≤ m) (hi : m < 3207689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207643
  · simpa only [same] using at3207643
  · exact False.elim (no_prime_in_gap (start:=3207644) (ds:=[2,3,2,821,2,23,2,3,2,59,2,5,2,3,2,7,2,29,2,3,2,5,2,157,2,3,2,43,2,7,2,3,2,11,2,17,2,3,2,457,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
