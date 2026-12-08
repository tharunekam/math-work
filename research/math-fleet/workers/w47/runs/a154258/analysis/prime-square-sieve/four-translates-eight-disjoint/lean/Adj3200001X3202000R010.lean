import AdjacentEightKernel
import Adj3200001X3202000P038
import Adj3200001X3202000P039

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3201361 : List Entry := [⟨2,10,2,10248712252267⟩,⟨3,11,3,10248712252231⟩,⟨11,18,11,10248712241827⟩,⟨27,2,6,10248712252283⟩,⟨2,23,5,10248712223641⟩,⟨3,3,8,10248712251881⟩,⟨11,21,4,10248712241377⟩,⟨27,7,9,10248712251179⟩]
private theorem at3201361 : Packed 3201361 :=
  packed_of_table table3201361 (by decide +kernel) ⟨p10248712252267,p10248712252231,p10248712241827,p10248712252283,p10248712223641,p10248712251881,p10248712241377,p10248712251179,True.intro⟩ (by decide +kernel)

theorem span3201361 {m : ℕ} (lo : 3201361 ≤ m) (hi : m < 3201371) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201361
  · simpa only [same] using at3201361
  · exact False.elim (no_prime_in_gap (start:=3201362) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201371 : List Entry := [⟨2,7,2,10248776279629⟩,⟨3,6,4,10248776279627⟩,⟨11,9,5,10248776279593⟩,⟨27,11,9,10248776278423⟩,⟨2,4,7,10248776279471⟩,⟨3,2,6,10248776279579⟩,⟨11,16,3,10248776278661⟩,⟨27,18,10,10248776274059⟩]
private theorem at3201371 : Packed 3201371 :=
  packed_of_table table3201371 (by decide +kernel) ⟨p10248776279629,p10248776279627,p10248776279593,p10248776278423,p10248776279471,p10248776279579,p10248776278661,p10248776274059,True.intro⟩ (by decide +kernel)

theorem span3201371 {m : ℕ} (lo : 3201371 ≤ m) (hi : m < 3201379) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201371
  · simpa only [same] using at3201371
  · exact False.elim (no_prime_in_gap (start:=3201372) (ds:=[2,7,2,3,2,349,2]) (by decide +kernel) (by omega) hi prime)

private def table3201379 : List Entry := [⟨2,13,4,10248827501401⟩,⟨3,17,9,10248827498891⟩,⟨11,15,8,10248827500601⟩,⟨27,5,6,10248827501599⟩,⟨2,8,10,10248827498597⟩,⟨3,21,5,10248827490673⟩,⟨11,18,2,10248827499067⟩,⟨27,19,3,10248827497483⟩]
private theorem at3201379 : Packed 3201379 :=
  packed_of_table table3201379 (by decide +kernel) ⟨p10248827501401,p10248827498891,p10248827500601,p10248827501599,p10248827498597,p10248827490673,p10248827499067,p10248827497483,True.intro⟩ (by decide +kernel)

theorem span3201379 {m : ℕ} (lo : 3201379 ≤ m) (hi : m < 3201391) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201379
  · simpa only [same] using at3201379
  · exact False.elim (no_prime_in_gap (start:=3201380) (ds:=[2,3,2,317,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3201391 : List Entry := [⟨2,7,4,10248904334861⟩,⟨3,17,9,10248904332131⟩,⟨11,18,2,10248904332307⟩,⟨27,9,5,10248904334849⟩,⟨2,5,8,10248904334437⟩,⟨3,19,3,10248904330699⟩,⟨11,10,12,10248904314101⟩,⟨27,13,6,10248904334611⟩]
private theorem at3201391 : Packed 3201391 :=
  packed_of_table table3201391 (by decide +kernel) ⟨p10248904334861,p10248904332131,p10248904332307,p10248904334849,p10248904334437,p10248904330699,p10248904314101,p10248904334611,True.intro⟩ (by decide +kernel)

theorem span3201391 {m : ℕ} (lo : 3201391 ≤ m) (hi : m < 3201409) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201391
  · simpa only [same] using at3201391
  · exact False.elim (no_prime_in_gap (start:=3201392) (ds:=[2,3,2,5,2,29,2,3,2,7,2,41,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3201409 : List Entry := [⟨2,14,4,10249019584897⟩,⟨3,13,3,10249019585047⟩,⟨11,9,7,10249019585089⟩,⟨27,12,8,10249019584723⟩,⟨2,8,13,10249019530973⟩,⟨3,15,5,10249019584649⟩,⟨11,10,9,10249019584081⟩,⟨27,3,10,10249019582281⟩]
private theorem at3201409 : Packed 3201409 :=
  packed_of_table table3201409 (by decide +kernel) ⟨p10249019584897,p10249019585047,p10249019585089,p10249019584723,p10249019530973,p10249019584649,p10249019584081,p10249019582281,True.intro⟩ (by decide +kernel)

theorem span3201409 {m : ℕ} (lo : 3201409 ≤ m) (hi : m < 3201421) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201409
  · simpa only [same] using at3201409
  · exact False.elim (no_prime_in_gap (start:=3201410) (ds:=[2,3,2,379,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3201421 : List Entry := [⟨2,8,5,10249096419197⟩,⟨3,2,6,10249096419179⟩,⟨11,7,9,10249096418083⟩,⟨27,23,3,10249096390607⟩,⟨2,10,7,10249096419019⟩,⟨3,12,4,10249096419091⟩,⟨11,9,10,10249096416193⟩,⟨27,15,13,10249096364369⟩]
private theorem at3201421 : Packed 3201421 :=
  packed_of_table table3201421 (by decide +kernel) ⟨p10249096419197,p10249096419179,p10249096418083,p10249096390607,p10249096419019,p10249096419091,p10249096416193,p10249096364369,True.intro⟩ (by decide +kernel)

theorem span3201421 {m : ℕ} (lo : 3201421 ≤ m) (hi : m < 3201427) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201421
  · simpa only [same] using at3201421
  · exact False.elim (no_prime_in_gap (start:=3201422) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3201427 : List Entry := [⟨2,11,4,10249134836233⟩,⟨3,5,9,10249134835171⟩,⟨11,24,5,10249134789947⟩,⟨27,9,2,10249134836321⟩,⟨2,8,11,10249134828389⟩,⟨3,17,6,10249134834671⟩,⟨11,25,3,10249134761311⟩,⟨27,6,7,10249134836179⟩]
private theorem at3201427 : Packed 3201427 :=
  packed_of_table table3201427 (by decide +kernel) ⟨p10249134836233,p10249134835171,p10249134789947,p10249134836321,p10249134828389,p10249134834671,p10249134761311,p10249134836179,True.intro⟩ (by decide +kernel)

theorem span3201427 {m : ℕ} (lo : 3201427 ≤ m) (hi : m < 3201431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201427
  · simpa only [same] using at3201427
  · exact False.elim (no_prime_in_gap (start:=3201428) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201431 : List Entry := [⟨2,2,4,10249160447753⟩,⟨3,3,10,10249160444737⟩,⟨11,9,8,10249160447297⟩,⟨27,5,9,10249160446627⟩,⟨2,7,2,10249160447749⟩,⟨3,21,7,10249160436649⟩,⟨11,17,6,10249160446111⟩,⟨27,18,5,10249160445179⟩]
private theorem at3201431 : Packed 3201431 :=
  packed_of_table table3201431 (by decide +kernel) ⟨p10249160447753,p10249160444737,p10249160447297,p10249160446627,p10249160447749,p10249160436649,p10249160446111,p10249160445179,True.intro⟩ (by decide +kernel)

theorem span3201431 {m : ℕ} (lo : 3201431 ≤ m) (hi : m < 3201437) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201431
  · simpa only [same] using at3201431
  · exact False.elim (no_prime_in_gap (start:=3201432) (ds:=[2,281,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201437 : List Entry := [⟨2,17,8,10249198862933⟩,⟨3,18,5,10249198862363⟩,⟨11,15,2,10249198864369⟩,⟨27,13,6,10249198864699⟩,⟨2,7,10,10249198861933⟩,⟨3,3,11,10249198857049⟩,⟨11,2,9,10249198863823⟩,⟨27,22,3,10249198847281⟩]
private theorem at3201437 : Packed 3201437 :=
  packed_of_table table3201437 (by decide +kernel) ⟨p10249198862933,p10249198862363,p10249198864369,p10249198864699,p10249198861933,p10249198857049,p10249198863823,p10249198847281,True.intro⟩ (by decide +kernel)

theorem span3201437 {m : ℕ} (lo : 3201437 ≤ m) (hi : m < 3201469) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201437
  · simpa only [same] using at3201437
  · exact False.elim (no_prime_in_gap (start:=3201438) (ds:=[2,23,2,3,2,7,2,5,2,3,2,257,2,11,2,3,2,5,2,7,2,3,2,67,2,31,2,3,2,701,2]) (by decide +kernel) (by omega) hi prime)

private def table3201469 : List Entry := [⟨2,7,4,10249403757941⟩,⟨3,3,7,10249403757793⟩,⟨11,15,11,10249403749441⟩,⟨27,10,9,10249403756777⟩,⟨2,13,8,10249403757289⟩,⟨3,17,6,10249403756303⟩,⟨11,11,12,10249403737147⟩,⟨27,18,5,10249403755379⟩]
private theorem at3201469 : Packed 3201469 :=
  packed_of_table table3201469 (by decide +kernel) ⟨p10249403757941,p10249403757793,p10249403749441,p10249403756777,p10249403757289,p10249403756303,p10249403737147,p10249403755379,True.intro⟩ (by decide +kernel)

theorem span3201469 {m : ℕ} (lo : 3201469 ≤ m) (hi : m < 3201487) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201469
  · simpa only [same] using at3201469
  · exact False.elim (no_prime_in_gap (start:=3201470) (ds:=[2,3,2,11,2,5,2,3,2,43,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
