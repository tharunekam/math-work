import AdjacentEightKernel
import Adj3200001X3220000P290
import Adj3200001X3220000P291

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215213 : List Entry := [⟨2,10,4,10337594635307⟩,⟨3,2,3,10337594635367⟩,⟨11,13,12,10337594614411⟩,⟨27,15,7,10337594634617⟩,⟨2,11,8,10337594634841⟩,⟨3,7,9,10337594634203⟩,⟨11,23,6,10337594606659⟩,⟨27,18,2,10337594632811⟩]
private theorem at3215213 : Packed 3215213 :=
  packed_of_table table3215213 (by decide +kernel) ⟨p10337594635307,p10337594635367,p10337594614411,p10337594634617,p10337594634841,p10337594634203,p10337594606659,p10337594632811,True.intro⟩ (by decide +kernel)

theorem span3215213 {m : ℕ} (lo : 3215213 ≤ m) (hi : m < 3215231) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215213
  · simpa only [same] using at3215213
  · exact False.elim (no_prime_in_gap (start:=3215214) (ds:=[2,5,2,3,2,7,2,79,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215231 : List Entry := [⟨2,4,7,10337710383191⟩,⟨3,6,4,10337710383347⟩,⟨11,15,5,10337710382737⟩,⟨27,14,6,10337710382947⟩,⟨2,5,8,10337710382917⟩,⟨3,11,9,10337710382119⟩,⟨11,2,15,10337710011271⟩,⟨27,19,12,10337710358471⟩]
private theorem at3215231 : Packed 3215231 :=
  packed_of_table table3215231 (by decide +kernel) ⟨p10337710383191,p10337710383347,p10337710382737,p10337710382947,p10337710382917,p10337710382119,p10337710011271,p10337710358471,True.intro⟩ (by decide +kernel)

theorem span3215231 {m : ℕ} (lo : 3215231 ≤ m) (hi : m < 3215257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215231
  · simpa only [same] using at3215231
  · exact False.elim (no_prime_in_gap (start:=3215232) (ds:=[2,7,2,3,2,19,2,23,2,3,2,107,2,5,2,3,2,61,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215257 : List Entry := [⟨2,16,2,10337877575063⟩,⟨3,10,6,10337877575933⟩,⟨11,15,11,10337877567529⟩,⟨27,6,7,10337877575899⟩,⟨2,20,13,10337877514997⟩,⟨3,5,9,10337877574891⟩,⟨11,23,3,10337877547399⟩,⟨27,21,4,10337877565121⟩]
private theorem at3215257 : Packed 3215257 :=
  packed_of_table table3215257 (by decide +kernel) ⟨p10337877575063,p10337877575933,p10337877567529,p10337877575899,p10337877514997,p10337877574891,p10337877547399,p10337877565121,True.intro⟩ (by decide +kernel)

theorem span3215257 {m : ℕ} (lo : 3215257 ≤ m) (hi : m < 3215273) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215257
  · simpa only [same] using at3215257
  · exact False.elim (no_prime_in_gap (start:=3215258) (ds:=[2,3,2,7,2,37,2,3,2,11,2,929,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215273 : List Entry := [⟨2,11,4,10337980464433⟩,⟨3,3,8,10337980464089⟩,⟨11,9,5,10337980464481⟩,⟨27,10,6,10337980464437⟩,⟨2,4,7,10337980464359⟩,⟨3,6,10,10337980461499⟩,⟨11,2,9,10337980463383⟩,⟨27,21,13,10337980399321⟩]
private theorem at3215273 : Packed 3215273 :=
  packed_of_table table3215273 (by decide +kernel) ⟨p10337980464433,p10337980464089,p10337980464481,p10337980464437,p10337980464359,p10337980461499,p10337980463383,p10337980399321,True.intro⟩ (by decide +kernel)

theorem span3215273 {m : ℕ} (lo : 3215273 ≤ m) (hi : m < 3215281) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215273
  · simpa only [same] using at3215273
  · exact False.elim (no_prime_in_gap (start:=3215274) (ds:=[2,5,2,3,2,607,2]) (by decide +kernel) (by omega) hi prime)

private def table3215281 : List Entry := [⟨2,5,4,10338031908949⟩,⟨3,7,3,10338031908947⟩,⟨11,9,8,10338031908497⟩,⟨27,15,5,10338031908353⟩,⟨2,8,10,10338031905917⟩,⟨3,25,9,10338031832783⟩,⟨11,10,12,10338031888181⟩,⟨27,21,7,10338031897873⟩]
private theorem at3215281 : Packed 3215281 :=
  packed_of_table table3215281 (by decide +kernel) ⟨p10338031908949,p10338031908947,p10338031908497,p10338031908353,p10338031905917,p10338031832783,p10338031888181,p10338031897873,True.intro⟩ (by decide +kernel)

theorem span3215281 {m : ℕ} (lo : 3215281 ≤ m) (hi : m < 3215291) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215281
  · simpa only [same] using at3215281
  · exact False.elim (no_prime_in_gap (start:=3215282) (ds:=[2,3,2,5,2,367,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215291 : List Entry := [⟨2,2,5,10338096214657⟩,⟨3,11,6,10338096214531⟩,⟨11,3,8,10338096214249⟩,⟨27,15,10,10338096211073⟩,⟨2,10,4,10338096214619⟩,⟨3,19,3,10338096210499⟩,⟨11,20,9,10338096206771⟩,⟨27,13,12,10338096193739⟩]
private theorem at3215291 : Packed 3215291 :=
  packed_of_table table3215291 (by decide +kernel) ⟨p10338096214657,p10338096214531,p10338096214249,p10338096211073,p10338096214619,p10338096210499,p10338096206771,p10338096193739,True.intro⟩ (by decide +kernel)

theorem span3215291 {m : ℕ} (lo : 3215291 ≤ m) (hi : m < 3215297) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215291
  · simpa only [same] using at3215291
  · exact False.elim (no_prime_in_gap (start:=3215292) (ds:=[2,563,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215297 : List Entry := [⟨2,5,4,10338134798197⟩,⟨3,19,6,10338134793967⟩,⟨11,9,5,10338134798161⟩,⟨27,11,9,10338134796991⟩,⟨2,10,7,10338134797987⟩,⟨3,22,3,10338134780497⟩,⟨11,23,12,10338134748827⟩,⟨27,17,15,10338134424539⟩]
private theorem at3215297 : Packed 3215297 :=
  packed_of_table table3215297 (by decide +kernel) ⟨p10338134798197,p10338134793967,p10338134798161,p10338134796991,p10338134797987,p10338134780497,p10338134748827,p10338134424539,True.intro⟩ (by decide +kernel)

theorem span3215297 {m : ℕ} (lo : 3215297 ≤ m) (hi : m < 3215299) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215297
  · simpa only [same] using at3215297
  · exact False.elim (no_prime_in_gap (start:=3215298) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215299 : List Entry := [⟨2,2,4,10338147659393⟩,⟨3,7,3,10338147659387⟩,⟨11,10,6,10338147659293⟩,⟨27,9,5,10338147659369⟩,⟨2,5,8,10338147658957⟩,⟨3,6,7,10338147659227⟩,⟨11,12,2,10338147659267⟩,⟨27,18,11,10338147648923⟩]
private theorem at3215299 : Packed 3215299 :=
  packed_of_table table3215299 (by decide +kernel) ⟨p10338147659393,p10338147659387,p10338147659293,p10338147659369,p10338147658957,p10338147659227,p10338147659267,p10338147648923,True.intro⟩ (by decide +kernel)

theorem span3215299 {m : ℕ} (lo : 3215299 ≤ m) (hi : m < 3215309) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215299
  · simpa only [same] using at3215299
  · exact False.elim (no_prime_in_gap (start:=3215300) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215309 : List Entry := [⟨2,5,4,10338211965469⟩,⟨3,7,3,10338211965467⟩,⟨11,8,6,10338211965407⟩,⟨27,9,5,10338211965449⟩,⟨2,2,13,10338211911193⟩,⟨3,3,10,10338211962457⟩,⟨11,15,7,10338211964713⟩,⟨27,21,8,10338211954121⟩]
private theorem at3215309 : Packed 3215309 :=
  packed_of_table table3215309 (by decide +kernel) ⟨p10338211965469,p10338211965467,p10338211965407,p10338211965449,p10338211911193,p10338211962457,p10338211964713,p10338211954121,True.intro⟩ (by decide +kernel)

theorem span3215309 {m : ℕ} (lo : 3215309 ≤ m) (hi : m < 3215339) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215309
  · simpa only [same] using at3215309
  · exact False.elim (no_prime_in_gap (start:=3215310) (ds:=[2,11,2,3,2,5,2,7,2,3,2,1327,2,59,2,3,2,257,2,13,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215339 : List Entry := [⟨2,4,2,10338404884919⟩,⟨3,11,6,10338404884771⟩,⟨11,18,10,10338404879323⟩,⟨27,22,3,10338404867233⟩,⟨2,8,7,10338404884733⟩,⟨3,27,14,10338404546377⟩,⟨11,24,5,10338404838539⟩,⟨27,19,12,10338404860031⟩]
private theorem at3215339 : Packed 3215339 :=
  packed_of_table table3215339 (by decide +kernel) ⟨p10338404884919,p10338404884771,p10338404879323,p10338404867233,p10338404884733,p10338404546377,p10338404838539,p10338404860031,True.intro⟩ (by decide +kernel)

theorem span3215339 {m : ℕ} (lo : 3215339 ≤ m) (hi : m < 3215341) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215339
  · simpa only [same] using at3215339
  · exact False.elim (no_prime_in_gap (start:=3215340) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
