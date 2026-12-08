import AdjacentEightKernel
import Adj3200001X3220000P205
import Adj3200001X3220000P206

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3200209 : List Entry := [⟨2,2,4,10241337643673⟩,⟨3,11,3,10241337643591⟩,⟨11,23,9,10241337613879⟩,⟨27,15,7,10241337642929⟩,⟨2,20,11,10241337628997⟩,⟨3,19,6,10241337639439⟩,⟨11,9,13,10241337589369⟩,⟨27,18,10,10241337638099⟩]
private theorem at3200209 : Packed 3200209 :=
  packed_of_table table3200209 (by decide +kernel) ⟨p10241337643673,p10241337643591,p10241337613879,p10241337642929,p10241337628997,p10241337639439,p10241337589369,p10241337638099,True.intro⟩ (by decide +kernel)

theorem span3200209 {m : ℕ} (lo : 3200209 ≤ m) (hi : m < 3200213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200209
  · simpa only [same] using at3200209
  · exact False.elim (no_prime_in_gap (start:=3200210) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200213 : List Entry := [⟨2,2,4,10241363245361⟩,⟨3,5,6,10241363245303⟩,⟨11,18,5,10241363242771⟩,⟨27,6,7,10241363245219⟩,⟨2,7,2,10241363245357⟩,⟨3,9,13,10241363191049⟩,⟨11,24,11,10241363191091⟩,⟨27,3,8,10241363244953⟩]
private theorem at3200213 : Packed 3200213 :=
  packed_of_table table3200213 (by decide +kernel) ⟨p10241363245361,p10241363245303,p10241363242771,p10241363245219,p10241363245357,p10241363191049,p10241363191091,p10241363244953,True.intro⟩ (by decide +kernel)

theorem span3200213 {m : ℕ} (lo : 3200213 ≤ m) (hi : m < 3200251) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200213
  · simpa only [same] using at3200213
  · exact False.elim (no_prime_in_gap (start:=3200214) (ds:=[2,5,2,3,2,11,2,167,2,3,2,5,2,19,2,3,2,83,2,17,2,3,2,29,2,7,2,3,2,23,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3200251 : List Entry := [⟨2,4,2,10241606462999⟩,⟨3,3,5,10241606462977⟩,⟨11,9,8,10241606462537⟩,⟨27,15,7,10241606462249⟩,⟨2,10,4,10241606462939⟩,⟨3,11,3,10241606462911⟩,⟨11,18,10,10241606457403⟩,⟨27,22,6,10241606445253⟩]
private theorem at3200251 : Packed 3200251 :=
  packed_of_table table3200251 (by decide +kernel) ⟨p10241606462999,p10241606462977,p10241606462537,p10241606462249,p10241606462939,p10241606462911,p10241606457403,p10241606445253,True.intro⟩ (by decide +kernel)

theorem span3200251 {m : ℕ} (lo : 3200251 ≤ m) (hi : m < 3200257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200251
  · simpa only [same] using at3200251
  · exact False.elim (no_prime_in_gap (start:=3200252) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200257 : List Entry := [⟨2,8,7,10241644865861⟩,⟨3,15,10,10241644862417⟩,⟨11,9,5,10241644866001⟩,⟨27,10,6,10241644865957⟩,⟨2,7,8,10241644865597⟩,⟨3,18,14,10241644721339⟩,⟨11,2,12,10241644845323⟩,⟨27,13,9,10241644864687⟩]
private theorem at3200257 : Packed 3200257 :=
  packed_of_table table3200257 (by decide +kernel) ⟨p10241644865861,p10241644862417,p10241644866001,p10241644865957,p10241644865597,p10241644721339,p10241644845323,p10241644864687,True.intro⟩ (by decide +kernel)

theorem span3200257 {m : ℕ} (lo : 3200257 ≤ m) (hi : m < 3200279) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200257
  · simpa only [same] using at3200257
  · exact False.elim (no_prime_in_gap (start:=3200258) (ds:=[2,3,2,181,2,11,2,3,2,7,2,719,2,3,2,113,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200279 : List Entry := [⟨2,5,4,10241785677829⟩,⟨3,11,3,10241785677751⟩,⟨11,12,2,10241785677707⟩,⟨27,7,6,10241785677791⟩,⟨2,10,5,10241785677763⟩,⟨3,6,13,10241785623547⟩,⟨11,9,8,10241785677377⟩,⟨27,15,7,10241785677089⟩]
private theorem at3200279 : Packed 3200279 :=
  packed_of_table table3200279 (by decide +kernel) ⟨p10241785677829,p10241785677751,p10241785677707,p10241785677791,p10241785677763,p10241785623547,p10241785677377,p10241785677089,True.intro⟩ (by decide +kernel)

theorem span3200279 {m : ℕ} (lo : 3200279 ≤ m) (hi : m < 3200287) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200279
  · simpa only [same] using at3200279
  · exact False.elim (no_prime_in_gap (start:=3200280) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200287 : List Entry := [⟨2,5,4,10241836882357⟩,⟨3,9,5,10241836882313⟩,⟨11,15,2,10241836881769⟩,⟨27,10,3,10241836882337⟩,⟨2,7,8,10241836881917⟩,⟨3,2,6,10241836882307⟩,⟨11,16,9,10241836880237⟩,⟨27,6,7,10241836882219⟩]
private theorem at3200287 : Packed 3200287 :=
  packed_of_table table3200287 (by decide +kernel) ⟨p10241836882357,p10241836882313,p10241836881769,p10241836882337,p10241836881917,p10241836882307,p10241836880237,p10241836882219,True.intro⟩ (by decide +kernel)

theorem span3200287 {m : ℕ} (lo : 3200287 ≤ m) (hi : m < 3200291) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200287
  · simpa only [same] using at3200287
  · exact False.elim (no_prime_in_gap (start:=3200288) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200291 : List Entry := [⟨2,10,4,10241862484619⟩,⟨3,6,7,10241862484507⟩,⟨11,20,3,10241862477923⟩,⟨27,14,6,10241862484267⟩,⟨2,11,8,10241862484153⟩,⟨3,21,10,10241862470713⟩,⟨11,15,11,10241862476161⟩,⟨27,19,9,10241862479371⟩]
private theorem at3200291 : Packed 3200291 :=
  packed_of_table table3200291 (by decide +kernel) ⟨p10241862484619,p10241862484507,p10241862477923,p10241862484267,p10241862484153,p10241862470713,p10241862476161,p10241862479371,True.intro⟩ (by decide +kernel)

theorem span3200291 {m : ℕ} (lo : 3200291 ≤ m) (hi : m < 3200297) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200291
  · simpa only [same] using at3200291
  · exact False.elim (no_prime_in_gap (start:=3200292) (ds:=[2,269,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200297 : List Entry := [⟨2,11,8,10241900887681⟩,⟨3,3,4,10241900888201⟩,⟨11,7,3,10241900888203⟩,⟨27,2,6,10241900888171⟩,⟨2,16,11,10241900879303⟩,⟨3,6,5,10241900888179⟩,⟨11,9,7,10241900888017⟩,⟨27,14,9,10241900886703⟩]
private theorem at3200297 : Packed 3200297 :=
  packed_of_table table3200297 (by decide +kernel) ⟨p10241900887681,p10241900888201,p10241900888203,p10241900888171,p10241900879303,p10241900888179,p10241900888017,p10241900886703,True.intro⟩ (by decide +kernel)

theorem span3200297 {m : ℕ} (lo : 3200297 ≤ m) (hi : m < 3200311) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200297
  · simpa only [same] using at3200297
  · exact False.elim (no_prime_in_gap (start:=3200298) (ds:=[2,53,2,3,2,19,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3200311 : List Entry := [⟨2,4,2,10241990496719⟩,⟨3,11,6,10241990496571⟩,⟨11,3,8,10241990496289⟩,⟨27,5,9,10241990495587⟩,⟨2,8,5,10241990496677⟩,⟨3,19,12,10241990471807⟩,⟨11,15,7,10241990495953⟩,⟨27,18,11,10241990486243⟩]
private theorem at3200311 : Packed 3200311 :=
  packed_of_table table3200311 (by decide +kernel) ⟨p10241990496719,p10241990496571,p10241990496289,p10241990495587,p10241990496677,p10241990471807,p10241990495953,p10241990486243,True.intro⟩ (by decide +kernel)

theorem span3200311 {m : ℕ} (lo : 3200311 ≤ m) (hi : m < 3200317) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200311
  · simpa only [same] using at3200311
  · exact False.elim (no_prime_in_gap (start:=3200312) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200317 : List Entry := [⟨2,26,2,10242028779097⟩,⟨3,6,5,10242028900459⟩,⟨11,9,7,10242028900297⟩,⟨27,11,3,10242028900423⟩,⟨2,28,11,10242028574759⟩,⟨3,15,10,10242028896857⟩,⟨11,7,12,10242028879751⟩,⟨27,12,8,10242028899931⟩]
private theorem at3200317 : Packed 3200317 :=
  packed_of_table table3200317 (by decide +kernel) ⟨p10242028779097,p10242028900459,p10242028900297,p10242028900423,p10242028574759,p10242028896857,p10242028879751,p10242028899931,True.intro⟩ (by decide +kernel)

theorem span3200317 {m : ℕ} (lo : 3200317 ≤ m) (hi : m < 3200333) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200317
  · simpa only [same] using at3200317
  · exact False.elim (no_prime_in_gap (start:=3200318) (ds:=[2,3,2,97,2,7,2,3,2,13,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
