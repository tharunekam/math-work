import AdjacentEightKernel
import Adj3200001X3220000P245
import Adj3200001X3220000P246

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207221 : List Entry := [⟨2,20,5,10286266536053⟩,⟨3,12,8,10286266542259⟩,⟨11,10,3,10286266542793⟩,⟨27,15,2,10286266542257⟩,⟨2,4,11,10286266534919⟩,⟨3,17,6,10286266541183⟩,⟨11,18,10,10286266537243⟩,⟨27,11,9,10286266541623⟩]
private theorem at3207221 : Packed 3207221 :=
  packed_of_table table3207221 (by decide +kernel) ⟨p10286266536053,p10286266542259,p10286266542793,p10286266542257,p10286266534919,p10286266541183,p10286266537243,p10286266541623,True.intro⟩ (by decide +kernel)

theorem span3207221 {m : ℕ} (lo : 3207221 ≤ m) (hi : m < 3207227) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207221
  · simpa only [same] using at3207221
  · exact False.elim (no_prime_in_gap (start:=3207222) (ds:=[2,67,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207227 : List Entry := [⟨2,4,2,10286305029527⟩,⟨3,11,3,10286305029439⟩,⟨11,10,6,10286305029421⟩,⟨27,3,8,10286305029113⟩,⟨2,7,7,10286305029349⟩,⟨3,13,9,10286305028143⟩,⟨11,5,12,10286305008799⟩,⟨27,18,11,10286305019051⟩]
private theorem at3207227 : Packed 3207227 :=
  packed_of_table table3207227 (by decide +kernel) ⟨p10286305029527,p10286305029439,p10286305029421,p10286305029113,p10286305029349,p10286305028143,p10286305008799,p10286305019051,True.intro⟩ (by decide +kernel)

theorem span3207227 {m : ℕ} (lo : 3207227 ≤ m) (hi : m < 3207251) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207227
  · simpa only [same] using at3207227
  · exact False.elim (no_prime_in_gap (start:=3207228) (ds:=[2,31,2,3,2,47,2,5,2,3,2,7,2,43,2,3,2,5,2,173,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207251 : List Entry := [⟨2,8,5,10286458976957⟩,⟨3,2,9,10286458975847⟩,⟨11,9,2,10286458976977⟩,⟨27,18,11,10286458966523⟩,⟨2,14,4,10286458976617⟩,⟨3,22,6,10286458959229⟩,⟨11,15,10,10286458973377⟩,⟨27,19,12,10286458952111⟩]
private theorem at3207251 : Packed 3207251 :=
  packed_of_table table3207251 (by decide +kernel) ⟨p10286458976957,p10286458975847,p10286458976977,p10286458966523,p10286458976617,p10286458959229,p10286458973377,p10286458952111,True.intro⟩ (by decide +kernel)

theorem span3207251 {m : ℕ} (lo : 3207251 ≤ m) (hi : m < 3207263) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207251
  · simpa only [same] using at3207251
  · exact False.elim (no_prime_in_gap (start:=3207252) (ds:=[2,7,2,3,2,19,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207263 : List Entry := [⟨2,2,4,10286535951161⟩,⟨3,9,5,10286535951113⟩,⟨11,10,6,10286535951061⟩,⟨27,17,9,10286535948443⟩,⟨2,7,2,10286535951157⟩,⟨3,3,8,10286535950729⟩,⟨11,15,7,10286535950401⟩,⟨27,6,10,10286535948163⟩]
private theorem at3207263 : Packed 3207263 :=
  packed_of_table table3207263 (by decide +kernel) ⟨p10286535951161,p10286535951113,p10286535951061,p10286535948443,p10286535951157,p10286535950729,p10286535950401,p10286535948163,True.intro⟩ (by decide +kernel)

theorem span3207263 {m : ℕ} (lo : 3207263 ≤ m) (hi : m < 3207277) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207263
  · simpa only [same] using at3207263
  · exact False.elim (no_prime_in_gap (start:=3207264) (ds:=[2,5,2,3,2,13,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207277 : List Entry := [⟨2,7,7,10286625754549⟩,⟨3,5,6,10286625754663⟩,⟨11,18,5,10286625752131⟩,⟨27,4,12,10286625734017⟩,⟨2,2,8,10286625754289⟩,⟨3,13,9,10286625753343⟩,⟨11,20,3,10286625747971⟩,⟨27,27,2,10286625558337⟩]
private theorem at3207277 : Packed 3207277 :=
  packed_of_table table3207277 (by decide +kernel) ⟨p10286625754549,p10286625754663,p10286625752131,p10286625734017,p10286625754289,p10286625753343,p10286625747971,p10286625558337,True.intro⟩ (by decide +kernel)

theorem span3207277 {m : ℕ} (lo : 3207277 ≤ m) (hi : m < 3207289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207277
  · simpa only [same] using at3207277
  · exact False.elim (no_prime_in_gap (start:=3207278) (ds:=[2,3,2,7,2,71,2,3,2,269,2]) (by decide +kernel) (by omega) hi prime)

private def table3207289 : List Entry := [⟨2,20,2,10286702722757⟩,⟨3,6,5,10286702729491⟩,⟨11,10,3,10286702729473⟩,⟨27,2,6,10286702729483⟩,⟨2,23,10,10286702697841⟩,⟨3,5,9,10286702728363⟩,⟨11,18,8,10286702726507⟩,⟨27,9,11,10286702721593⟩]
private theorem at3207289 : Packed 3207289 :=
  packed_of_table table3207289 (by decide +kernel) ⟨p10286702722757,p10286702729491,p10286702729473,p10286702729483,p10286702697841,p10286702728363,p10286702726507,p10286702721593,True.intro⟩ (by decide +kernel)

theorem span3207289 {m : ℕ} (lo : 3207289 ≤ m) (hi : m < 3207301) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207289
  · simpa only [same] using at3207289
  · exact False.elim (no_prime_in_gap (start:=3207290) (ds:=[2,3,2,89,2,5,2,3,2,59,2]) (by decide +kernel) (by omega) hi prime)

private def table3207301 : List Entry := [⟨2,4,2,10286779704599⟩,⟨3,3,5,10286779704577⟩,⟨11,10,6,10286779704493⟩,⟨27,19,9,10286779699291⟩,⟨2,2,7,10286779704433⟩,⟨3,11,3,10286779704511⟩,⟨11,9,8,10286779704137⟩,⟨27,20,12,10286779677127⟩]
private theorem at3207301 : Packed 3207301 :=
  packed_of_table table3207301 (by decide +kernel) ⟨p10286779704599,p10286779704577,p10286779704493,p10286779699291,p10286779704433,p10286779704511,p10286779704137,p10286779677127,True.intro⟩ (by decide +kernel)

theorem span3207301 {m : ℕ} (lo : 3207301 ≤ m) (hi : m < 3207329) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207301
  · simpa only [same] using at3207301
  · exact False.elim (no_prime_in_gap (start:=3207302) (ds:=[2,3,2,5,2,41,2,3,2,313,2,29,2,3,2,103,2,61,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207329 : List Entry := [⟨2,7,7,10286959314061⟩,⟨3,6,5,10286959314211⟩,⟨11,18,2,10286959311667⟩,⟨27,13,9,10286959312879⟩,⟨2,19,4,10286959310053⟩,⟨3,21,8,10286959302857⟩,⟨11,9,10,10286959311193⟩,⟨27,17,6,10286959312607⟩]
private theorem at3207329 : Packed 3207329 :=
  packed_of_table table3207329 (by decide +kernel) ⟨p10286959314061,p10286959314211,p10286959311667,p10286959312879,p10286959310053,p10286959302857,p10286959311193,p10286959312607,True.intro⟩ (by decide +kernel)

theorem span3207329 {m : ℕ} (lo : 3207329 ≤ m) (hi : m < 3207331) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207329
  · simpa only [same] using at3207329
  · exact False.elim (no_prime_in_gap (start:=3207330) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207331 : List Entry := [⟨2,8,5,10286972143517⟩,⟨3,2,9,10286972142407⟩,⟨11,9,7,10286972143369⟩,⟨27,19,6,10286972139343⟩,⟨2,10,2,10286972143507⟩,⟨3,15,10,10286972139929⟩,⟨11,18,4,10286972140979⟩,⟨27,21,8,10286972132201⟩]
private theorem at3207331 : Packed 3207331 :=
  packed_of_table table3207331 (by decide +kernel) ⟨p10286972143517,p10286972142407,p10286972143369,p10286972139343,p10286972143507,p10286972139929,p10286972140979,p10286972132201,True.intro⟩ (by decide +kernel)

theorem span3207331 {m : ℕ} (lo : 3207331 ≤ m) (hi : m < 3207341) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207331
  · simpa only [same] using at3207331
  · exact False.elim (no_prime_in_gap (start:=3207332) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207341 : List Entry := [⟨2,2,8,10287036289841⟩,⟨3,3,11,10287036282361⟩,⟨11,8,6,10287036290207⟩,⟨27,14,3,10287036289927⟩,⟨2,17,4,10287036288677⟩,⟨3,21,2,10287036279337⟩,⟨11,15,5,10287036289657⟩,⟨27,10,9,10287036289097⟩]
private theorem at3207341 : Packed 3207341 :=
  packed_of_table table3207341 (by decide +kernel) ⟨p10287036289841,p10287036282361,p10287036290207,p10287036289927,p10287036288677,p10287036279337,p10287036289657,p10287036289097,True.intro⟩ (by decide +kernel)

theorem span3207341 {m : ℕ} (lo : 3207341 ≤ m) (hi : m < 3207361) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207341
  · simpa only [same] using at3207341
  · exact False.elim (no_prime_in_gap (start:=3207342) (ds:=[2,311,2,3,2,11,2,997,2,3,2,31,2,5,2,3,2,1327,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
