import AdjacentEightKernel
import Adj3200001X3220000P310
import Adj3200001X3220000P311

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218669 : List Entry := [⟨2,2,5,10359830131537⟩,⟨3,11,3,10359830131471⟩,⟨11,8,6,10359830131487⟩,⟨27,6,8,10359830131139⟩,⟨2,20,2,10359830124797⟩,⟨3,12,4,10359830131411⟩,⟨11,24,11,10359830077283⟩,⟨27,5,9,10359830130427⟩]
private theorem at3218669 : Packed 3218669 :=
  packed_of_table table3218669 (by decide +kernel) ⟨p10359830131537,p10359830131471,p10359830131487,p10359830131139,p10359830124797,p10359830131411,p10359830077283,p10359830130427,True.intro⟩ (by decide +kernel)

theorem span3218669 {m : ℕ} (lo : 3218669 ≤ m) (hi : m < 3218693) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218669
  · simpa only [same] using at3218669
  · exact False.elim (no_prime_in_gap (start:=3218670) (ds:=[2,563,2,3,2,5,2,7,2,3,2,29,2,13,2,3,2,337,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218693 : List Entry := [⟨2,2,4,10359984628241⟩,⟨3,5,3,10359984628243⟩,⟨11,9,7,10359984628057⟩,⟨27,12,8,10359984627691⟩,⟨2,4,5,10359984628223⟩,⟨3,11,6,10359984628099⟩,⟨11,15,2,10359984627649⟩,⟨27,18,11,10359984617771⟩]
private theorem at3218693 : Packed 3218693 :=
  packed_of_table table3218693 (by decide +kernel) ⟨p10359984628241,p10359984628243,p10359984628057,p10359984627691,p10359984628223,p10359984628099,p10359984627649,p10359984617771,True.intro⟩ (by decide +kernel)

theorem span3218693 {m : ℕ} (lo : 3218693 ≤ m) (hi : m < 3218707) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218693
  · simpa only [same] using at3218693
  · exact False.elim (no_prime_in_gap (start:=3218694) (ds:=[2,5,2,3,2,11,2,47,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218707 : List Entry := [⟨2,4,5,10360074751823⟩,⟨3,5,6,10360074751783⟩,⟨11,9,7,10360074751657⟩,⟨27,13,3,10360074751639⟩,⟨2,17,2,10360074750253⟩,⟨3,6,10,10360074748819⟩,⟨11,15,4,10360074751241⟩,⟨27,12,8,10360074751291⟩]
private theorem at3218707 : Packed 3218707 :=
  packed_of_table table3218707 (by decide +kernel) ⟨p10360074751823,p10360074751783,p10360074751657,p10360074751639,p10360074750253,p10360074748819,p10360074751241,p10360074751291,True.intro⟩ (by decide +kernel)

theorem span3218707 {m : ℕ} (lo : 3218707 ≤ m) (hi : m < 3218711) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218707
  · simpa only [same] using at3218707
  · exact False.elim (no_prime_in_gap (start:=3218708) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218711 : List Entry := [⟨2,14,4,10360100501137⟩,⟨3,7,6,10360100501447⟩,⟨11,12,5,10360100501363⟩,⟨27,6,7,10360100501371⟩,⟨2,5,8,10360100501077⟩,⟨3,15,2,10360100500913⟩,⟨11,16,9,10360100499389⟩,⟨27,26,3,10360100380151⟩]
private theorem at3218711 : Packed 3218711 :=
  packed_of_table table3218711 (by decide +kernel) ⟨p10360100501137,p10360100501447,p10360100501363,p10360100501371,p10360100501077,p10360100500913,p10360100499389,p10360100380151,True.intro⟩ (by decide +kernel)

theorem span3218711 {m : ℕ} (lo : 3218711 ≤ m) (hi : m < 3218713) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218711
  · simpa only [same] using at3218711
  · exact False.elim (no_prime_in_gap (start:=3218712) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3218713 : List Entry := [⟨2,10,4,10360113376307⟩,⟨3,3,7,10360113376201⟩,⟨11,9,5,10360113376321⟩,⟨27,12,8,10360113375811⟩,⟨2,4,11,10360113368447⟩,⟨3,14,3,10360113375991⟩,⟨11,15,2,10360113375769⟩,⟨27,19,6,10360113372151⟩]
private theorem at3218713 : Packed 3218713 :=
  packed_of_table table3218713 (by decide +kernel) ⟨p10360113376307,p10360113376201,p10360113376321,p10360113375811,p10360113368447,p10360113375991,p10360113375769,p10360113372151,True.intro⟩ (by decide +kernel)

theorem span3218713 {m : ℕ} (lo : 3218713 ≤ m) (hi : m < 3218717) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218713
  · simpa only [same] using at3218713
  · exact False.elim (no_prime_in_gap (start:=3218714) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218717 : List Entry := [⟨2,8,7,10360139125901⟩,⟨3,11,6,10360139125939⟩,⟨11,3,8,10360139125657⟩,⟨27,4,12,10360139105377⟩,⟨2,17,10,10360139121469⟩,⟨3,13,9,10360139124703⟩,⟨11,20,3,10360139119331⟩,⟨27,18,13,10360139069243⟩]
private theorem at3218717 : Packed 3218717 :=
  packed_of_table table3218717 (by decide +kernel) ⟨p10360139125901,p10360139125939,p10360139125657,p10360139105377,p10360139121469,p10360139124703,p10360139119331,p10360139069243,True.intro⟩ (by decide +kernel)

theorem span3218717 {m : ℕ} (lo : 3218717 ≤ m) (hi : m < 3218737) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218717
  · simpa only [same] using at3218717
  · exact False.elim (no_prime_in_gap (start:=3218718) (ds:=[2,7,2,3,2,181,2,5,2,3,2,17,2,631,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218737 : List Entry := [⟨2,17,2,10360267873573⟩,⟨3,15,10,10360267871537⟩,⟨11,9,5,10360267875121⟩,⟨27,13,3,10360267874959⟩,⟨2,22,8,10360267857019⟩,⟨3,21,14,10360267722097⟩,⟨11,16,6,10360267874129⟩,⟨27,2,9,10360267874039⟩]
private theorem at3218737 : Packed 3218737 :=
  packed_of_table table3218737 (by decide +kernel) ⟨p10360267873573,p10360267871537,p10360267875121,p10360267874959,p10360267857019,p10360267722097,p10360267874129,p10360267874039,True.intro⟩ (by decide +kernel)

theorem span3218737 {m : ℕ} (lo : 3218737 ≤ m) (hi : m < 3218749) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218737
  · simpa only [same] using at3218737
  · exact False.elim (no_prime_in_gap (start:=3218738) (ds:=[2,3,2,37,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3218749 : List Entry := [⟨2,10,2,10360345124947⟩,⟨3,6,5,10360345124971⟩,⟨11,9,7,10360345124809⟩,⟨27,7,9,10360345123859⟩,⟨2,19,4,10360345120813⟩,⟨3,18,11,10360345114499⟩,⟨11,30,16,10360343318803⟩,⟨27,17,6,10360345123367⟩]
private theorem at3218749 : Packed 3218749 :=
  packed_of_table table3218749 (by decide +kernel) ⟨p10360345124947,p10360345124971,p10360345124809,p10360345123859,p10360345120813,p10360345114499,p10360343318803,p10360345123367,True.intro⟩ (by decide +kernel)

theorem span3218749 {m : ℕ} (lo : 3218749 ≤ m) (hi : m < 3218767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218749
  · simpa only [same] using at3218749
  · exact False.elim (no_prime_in_gap (start:=3218750) (ds:=[2,3,2,823,2,5,2,3,2,1069,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218767 : List Entry := [⟨2,16,2,10360460999303⟩,⟨3,5,3,10360461000283⟩,⟨11,25,9,10360460924119⟩,⟨27,12,8,10360460999731⟩,⟨2,17,10,10360460995669⟩,⟨3,6,11,10360460992363⟩,⟨11,26,6,10360460878843⟩,⟨27,21,7,10360460989201⟩]
private theorem at3218767 : Packed 3218767 :=
  packed_of_table table3218767 (by decide +kernel) ⟨p10360460999303,p10360461000283,p10360460924119,p10360460999731,p10360460995669,p10360460992363,p10360460878843,p10360460989201,True.intro⟩ (by decide +kernel)

theorem span3218767 {m : ℕ} (lo : 3218767 ≤ m) (hi : m < 3218773) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218767
  · simpa only [same] using at3218767
  · exact False.elim (no_prime_in_gap (start:=3218768) (ds:=[2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3218773 : List Entry := [⟨2,5,4,10360499625517⟩,⟨3,15,2,10360499624921⟩,⟨11,10,3,10360499625481⟩,⟨27,2,9,10360499624399⟩,⟨2,8,7,10360499625341⟩,⟨3,17,6,10360499623871⟩,⟨11,18,5,10360499622931⟩,⟨27,4,12,10360499604817⟩]
private theorem at3218773 : Packed 3218773 :=
  packed_of_table table3218773 (by decide +kernel) ⟨p10360499625517,p10360499624921,p10360499625481,p10360499624399,p10360499625341,p10360499623871,p10360499622931,p10360499604817,True.intro⟩ (by decide +kernel)

theorem span3218773 {m : ℕ} (lo : 3218773 ≤ m) (hi : m < 3218777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218773
  · simpa only [same] using at3218773
  · exact False.elim (no_prime_in_gap (start:=3218774) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
