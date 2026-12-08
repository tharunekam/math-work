import AdjacentEightKernel
import Adj3200001X3220000P309
import Adj3200001X3220000P310

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218357 : List Entry := [⟨2,10,4,10357821779387⟩,⟨3,6,5,10357821779419⟩,⟨11,12,7,10357821779147⟩,⟨27,11,9,10357821778231⟩,⟨2,2,8,10357821779009⟩,⟨3,17,6,10357821777791⟩,⟨11,15,11,10357821770929⟩,⟨27,13,12,10357821758507⟩]
private theorem at3218357 : Packed 3218357 :=
  packed_of_table table3218357 (by decide +kernel) ⟨p10357821779387,p10357821779419,p10357821779147,p10357821778231,p10357821779009,p10357821777791,p10357821770929,p10357821758507,True.intro⟩ (by decide +kernel)

theorem span3218357 {m : ℕ} (lo : 3218357 ≤ m) (hi : m < 3218399) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218357
  · simpa only [same] using at3218357
  · exact False.elim (no_prime_in_gap (start:=3218358) (ds:=[2,71,2,3,2,97,2,5,2,3,2,7,2,13,2,3,2,5,2,41,2,3,2,79,2,7,2,3,2,1787,2,17,2,3,2,1693,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218399 : List Entry := [⟨2,4,2,10358092123199⟩,⟨3,2,6,10358092123139⟩,⟨11,18,5,10358092120603⟩,⟨27,5,9,10358092122067⟩,⟨2,20,7,10358092116269⟩,⟨3,11,3,10358092123111⟩,⟨11,12,10,10358092120043⟩,⟨27,15,11,10358092114697⟩]
private theorem at3218399 : Packed 3218399 :=
  packed_of_table table3218399 (by decide +kernel) ⟨p10358092123199,p10358092123139,p10358092120603,p10358092122067,p10358092116269,p10358092123111,p10358092120043,p10358092114697,True.intro⟩ (by decide +kernel)

theorem span3218399 {m : ℕ} (lo : 3218399 ≤ m) (hi : m < 3218417) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218399
  · simpa only [same] using at3218399
  · exact False.elim (no_prime_in_gap (start:=3218400) (ds:=[2,479,2,3,2,5,2,509,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218417 : List Entry := [⟨2,7,4,10358207985869⟩,⟨3,5,6,10358207985823⟩,⟨11,12,5,10358207985731⟩,⟨27,19,3,10358207981731⟩,⟨2,2,7,10358207985721⟩,⟨3,9,10,10358207982833⟩,⟨11,3,8,10358207985457⟩,⟨27,29,9,10358207470531⟩]
private theorem at3218417 : Packed 3218417 :=
  packed_of_table table3218417 (by decide +kernel) ⟨p10358207985869,p10358207985823,p10358207985731,p10358207981731,p10358207985721,p10358207982833,p10358207985457,p10358207470531,True.intro⟩ (by decide +kernel)

theorem span3218417 {m : ℕ} (lo : 3218417 ≤ m) (hi : m < 3218431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218417
  · simpa only [same] using at3218417
  · exact False.elim (no_prime_in_gap (start:=3218418) (ds:=[2,47,2,3,2,13,2,5,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3218431 : List Entry := [⟨2,7,7,10358298101581⟩,⟨3,2,9,10358298100607⟩,⟨11,8,6,10358298101687⟩,⟨27,9,5,10358298101729⟩,⟨2,13,4,10358298101521⟩,⟨3,18,2,10358298099179⟩,⟨11,23,12,10358298052379⟩,⟨27,17,3,10358298100187⟩]
private theorem at3218431 : Packed 3218431 :=
  packed_of_table table3218431 (by decide +kernel) ⟨p10358298101581,p10358298100607,p10358298101687,p10358298101729,p10358298101521,p10358298099179,p10358298052379,p10358298100187,True.intro⟩ (by decide +kernel)

theorem span3218431 {m : ℕ} (lo : 3218431 ≤ m) (hi : m < 3218437) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218431
  · simpa only [same] using at3218431
  · exact False.elim (no_prime_in_gap (start:=3218432) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218437 : List Entry := [⟨2,11,8,10358336722441⟩,⟨3,10,3,10358336722913⟩,⟨11,18,10,10358336717371⟩,⟨27,12,4,10358336722843⟩,⟨2,20,7,10358336716037⟩,⟨3,15,5,10358336722337⟩,⟨11,5,12,10358336702239⟩,⟨27,7,9,10358336721827⟩]
private theorem at3218437 : Packed 3218437 :=
  packed_of_table table3218437 (by decide +kernel) ⟨p10358336722441,p10358336722913,p10358336717371,p10358336722843,p10358336716037,p10358336722337,p10358336702239,p10358336721827,True.intro⟩ (by decide +kernel)

theorem span3218437 {m : ℕ} (lo : 3218437 ≤ m) (hi : m < 3218447) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218437
  · simpa only [same] using at3218437
  · exact False.elim (no_prime_in_gap (start:=3218438) (ds:=[2,3,2,103,2,109,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218447 : List Entry := [⟨2,13,4,10358401091569⟩,⟨3,11,6,10358401091659⟩,⟨11,12,5,10358401091651⟩,⟨27,17,9,10358401089083⟩,⟨2,7,10,10358401088773⟩,⟨3,19,3,10358401087627⟩,⟨11,22,12,10358401053373⟩,⟨27,3,11,10358401083913⟩]
private theorem at3218447 : Packed 3218447 :=
  packed_of_table table3218447 (by decide +kernel) ⟨p10358401091569,p10358401091659,p10358401091651,p10358401089083,p10358401088773,p10358401087627,p10358401053373,p10358401083913,True.intro⟩ (by decide +kernel)

theorem span3218447 {m : ℕ} (lo : 3218447 ≤ m) (hi : m < 3218471) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218447
  · simpa only [same] using at3218447
  · exact False.elim (no_prime_in_gap (start:=3218448) (ds:=[2,13,2,3,2,7,2,5,2,3,2,23,2,641,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218471 : List Entry := [⟨2,7,7,10358555577661⟩,⟨3,9,2,10358555577809⟩,⟨11,8,6,10358555577767⟩,⟨27,13,3,10358555577631⟩,⟨2,5,8,10358555577397⟩,⟨3,17,9,10358555575091⟩,⟨11,18,5,10358555575243⟩,⟨27,3,10,10358555574841⟩]
private theorem at3218471 : Packed 3218471 :=
  packed_of_table table3218471 (by decide +kernel) ⟨p10358555577661,p10358555577809,p10358555577767,p10358555577631,p10358555577397,p10358555575091,p10358555575243,p10358555574841,True.intro⟩ (by decide +kernel)

theorem span3218471 {m : ℕ} (lo : 3218471 ≤ m) (hi : m < 3218473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218471
  · simpa only [same] using at3218471
  · exact False.elim (no_prime_in_gap (start:=3218472) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3218473 : List Entry := [⟨2,10,4,10358568451667⟩,⟨3,5,3,10358568451723⟩,⟨11,9,5,10358568451681⟩,⟨27,12,8,10358568451171⟩,⟨2,17,10,10358568447109⟩,⟨3,6,11,10358568443803⟩,⟨11,7,6,10358568451663⟩,⟨27,22,12,10358568413309⟩]
private theorem at3218473 : Packed 3218473 :=
  packed_of_table table3218473 (by decide +kernel) ⟨p10358568451667,p10358568451723,p10358568451681,p10358568451171,p10358568447109,p10358568443803,p10358568451663,p10358568413309,True.intro⟩ (by decide +kernel)

theorem span3218473 {m : ℕ} (lo : 3218473 ≤ m) (hi : m < 3218477) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218473
  · simpa only [same] using at3218473
  · exact False.elim (no_prime_in_gap (start:=3218474) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218477 : List Entry := [⟨2,17,8,10358594197493⟩,⟨3,11,3,10358594199439⟩,⟨11,2,9,10358594198383⟩,⟨27,7,6,10358594199479⟩,⟨2,4,11,10358594191607⟩,⟨3,9,7,10358594199329⟩,⟨11,13,12,10358594178571⟩,⟨27,6,10,10358594196523⟩]
private theorem at3218477 : Packed 3218477 :=
  packed_of_table table3218477 (by decide +kernel) ⟨p10358594197493,p10358594199439,p10358594198383,p10358594199479,p10358594191607,p10358594199329,p10358594178571,p10358594196523,True.intro⟩ (by decide +kernel)

theorem span3218477 {m : ℕ} (lo : 3218477 ≤ m) (hi : m < 3218483) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218477
  · simpa only [same] using at3218477
  · exact False.elim (no_prime_in_gap (start:=3218478) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218483 : List Entry := [⟨2,8,11,10358632813349⟩,⟨3,6,2,10358632821283⟩,⟨11,4,6,10358632821233⟩,⟨27,3,8,10358632820873⟩,⟨2,25,10,10358632743241⟩,⟨3,14,3,10358632820911⟩,⟨11,10,9,10358632820089⟩,⟨27,18,5,10358632818707⟩]
private theorem at3218483 : Packed 3218483 :=
  packed_of_table table3218483 (by decide +kernel) ⟨p10358632813349,p10358632821283,p10358632821233,p10358632820873,p10358632743241,p10358632820911,p10358632820089,p10358632818707,True.intro⟩ (by decide +kernel)

theorem span3218483 {m : ℕ} (lo : 3218483 ≤ m) (hi : m < 3218503) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218483
  · simpa only [same] using at3218483
  · exact False.elim (no_prime_in_gap (start:=3218484) (ds:=[2,5,2,3,2,433,2,17,2,3,2,5,2,73,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
