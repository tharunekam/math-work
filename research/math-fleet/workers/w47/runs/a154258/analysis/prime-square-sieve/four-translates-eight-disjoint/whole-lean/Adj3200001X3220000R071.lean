import AdjacentEightKernel
import Adj3200001X3220000P263
import Adj3200001X3220000P264

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210287 : List Entry := [⟨2,10,7,10305942622147⟩,⟨3,14,3,10305942621991⟩,⟨11,8,9,10305942621203⟩,⟨27,9,10,10305942619337⟩,⟨2,4,11,10305942614447⟩,⟨3,13,12,10305942601403⟩,⟨11,17,6,10305942620719⟩,⟨27,18,14,10305942477683⟩]
private theorem at3210287 : Packed 3210287 :=
  packed_of_table table3210287 (by decide +kernel) ⟨p10305942622147,p10305942621991,p10305942621203,p10305942619337,p10305942614447,p10305942601403,p10305942620719,p10305942477683,True.intro⟩ (by decide +kernel)

theorem span3210287 {m : ℕ} (lo : 3210287 ≤ m) (hi : m < 3210289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210287
  · simpa only [same] using at3210287
  · exact False.elim (no_prime_in_gap (start:=3210288) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3210289 : List Entry := [⟨2,5,4,10305955463509⟩,⟨3,12,8,10305955462939⟩,⟨11,9,7,10305955463329⟩,⟨27,14,6,10305955463107⟩,⟨2,2,5,10305955463497⟩,⟨3,3,10,10305955460497⟩,⟨11,4,9,10305955462373⟩,⟨27,18,2,10305955460963⟩]
private theorem at3210289 : Packed 3210289 :=
  packed_of_table table3210289 (by decide +kernel) ⟨p10305955463509,p10305955462939,p10305955463329,p10305955463107,p10305955463497,p10305955460497,p10305955462373,p10305955460963,True.intro⟩ (by decide +kernel)

theorem span3210289 {m : ℕ} (lo : 3210289 ≤ m) (hi : m < 3210293) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210289
  · simpa only [same] using at3210289
  · exact False.elim (no_prime_in_gap (start:=3210290) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210293 : List Entry := [⟨2,10,7,10305981145627⟩,⟨3,5,6,10305981145783⟩,⟨11,7,9,10305981144691⟩,⟨27,3,8,10305981145433⟩,⟨2,13,4,10305981145609⟩,⟨3,15,5,10305981145217⟩,⟨11,9,10,10305981142801⟩,⟨27,18,2,10305981143291⟩]
private theorem at3210293 : Packed 3210293 :=
  packed_of_table table3210293 (by decide +kernel) ⟨p10305981145627,p10305981145783,p10305981144691,p10305981145433,p10305981145609,p10305981145217,p10305981142801,p10305981143291,True.intro⟩ (by decide +kernel)

theorem span3210293 {m : ℕ} (lo : 3210293 ≤ m) (hi : m < 3210301) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210293
  · simpa only [same] using at3210293
  · exact False.elim (no_prime_in_gap (start:=3210294) (ds:=[2,5,2,3,2,307,2]) (by decide +kernel) (by omega) hi prime)

private def table3210301 : List Entry := [⟨2,5,4,10306032510589⟩,⟨3,6,7,10306032510427⟩,⟨11,15,2,10306032510001⟩,⟨27,21,10,10306032496657⟩,⟨2,19,8,10306032505981⟩,⟨3,13,6,10306032510307⟩,⟨11,9,11,10306032502657⟩,⟨27,11,12,10306032489803⟩]
private theorem at3210301 : Packed 3210301 :=
  packed_of_table table3210301 (by decide +kernel) ⟨p10306032510589,p10306032510427,p10306032510001,p10306032496657,p10306032505981,p10306032510307,p10306032502657,p10306032489803,True.intro⟩ (by decide +kernel)

theorem span3210301 {m : ℕ} (lo : 3210301 ≤ m) (hi : m < 3210307) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210301
  · simpa only [same] using at3210301
  · exact False.elim (no_prime_in_gap (start:=3210302) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210307 : List Entry := [⟨2,11,4,10306071034153⟩,⟨3,6,5,10306071034219⟩,⟨11,17,3,10306071032659⟩,⟨27,2,9,10306071033119⟩,⟨2,4,7,10306071034079⟩,⟨3,15,11,10306071025721⟩,⟨11,21,8,10306071022873⟩,⟨27,18,2,10306071031691⟩]
private theorem at3210307 : Packed 3210307 :=
  packed_of_table table3210307 (by decide +kernel) ⟨p10306071034153,p10306071034219,p10306071032659,p10306071033119,p10306071034079,p10306071025721,p10306071022873,p10306071031691,True.intro⟩ (by decide +kernel)

theorem span3210307 {m : ℕ} (lo : 3210307 ≤ m) (hi : m < 3210313) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210307
  · simpa only [same] using at3210307
  · exact False.elim (no_prime_in_gap (start:=3210308) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3210313 : List Entry := [⟨2,4,2,10306109557967⟩,⟨3,5,3,10306109557963⟩,⟨11,18,4,10306109555387⟩,⟨27,11,9,10306109556751⟩,⟨2,20,5,10306109551181⟩,⟨3,17,6,10306109556311⟩,⟨11,22,12,10306109519533⟩,⟨27,3,11,10306109550073⟩]
private theorem at3210313 : Packed 3210313 :=
  packed_of_table table3210313 (by decide +kernel) ⟨p10306109557967,p10306109557963,p10306109555387,p10306109556751,p10306109551181,p10306109556311,p10306109519533,p10306109550073,True.intro⟩ (by decide +kernel)

theorem span3210313 {m : ℕ} (lo : 3210313 ≤ m) (hi : m < 3210349) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210313
  · simpa only [same] using at3210313
  · exact False.elim (no_prime_in_gap (start:=3210314) (ds:=[2,3,2,11,2,7,2,3,2,79,2,5,2,3,2,29,2,17,2,3,2,5,2,13,2,3,2,41,2,547,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3210349 : List Entry := [⟨2,10,4,10306340701739⟩,⟨3,3,8,10306340701361⟩,⟨11,12,2,10306340701667⟩,⟨27,2,6,10306340701763⟩,⟨2,7,7,10306340701621⟩,⟨3,9,11,10306340693849⟩,⟨11,4,9,10306340700653⟩,⟨27,15,5,10306340701193⟩]
private theorem at3210349 : Packed 3210349 :=
  packed_of_table table3210349 (by decide +kernel) ⟨p10306340701739,p10306340701361,p10306340701667,p10306340701763,p10306340701621,p10306340693849,p10306340700653,p10306340701193,True.intro⟩ (by decide +kernel)

theorem span3210349 {m : ℕ} (lo : 3210349 ≤ m) (hi : m < 3210353) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210349
  · simpa only [same] using at3210349
  · exact False.elim (no_prime_in_gap (start:=3210350) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210353 : List Entry := [⟨2,8,7,10306366384421⟩,⟨3,10,6,10306366384493⟩,⟨11,4,9,10306366383461⟩,⟨27,6,10,10306366381603⟩,⟨2,19,4,10306366380421⟩,⟨3,15,11,10306366376081⟩,⟨11,7,12,10306366363871⟩,⟨27,21,13,10306366319401⟩]
private theorem at3210353 : Packed 3210353 :=
  packed_of_table table3210353 (by decide +kernel) ⟨p10306366384421,p10306366384493,p10306366383461,p10306366381603,p10306366380421,p10306366376081,p10306366363871,p10306366319401,True.intro⟩ (by decide +kernel)

theorem span3210353 {m : ℕ} (lo : 3210353 ≤ m) (hi : m < 3210359) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210353
  · simpa only [same] using at3210353
  · exact False.elim (no_prime_in_gap (start:=3210354) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210359 : List Entry := [⟨2,2,5,10306404908857⟩,⟨3,7,3,10306404908867⟩,⟨11,15,7,10306404908113⟩,⟨27,24,8,10306404862099⟩,⟨2,22,4,10306404891163⟩,⟨3,9,11,10306404900929⟩,⟨11,10,9,10306404907681⟩,⟨27,3,13,10306404854617⟩]
private theorem at3210359 : Packed 3210359 :=
  packed_of_table table3210359 (by decide +kernel) ⟨p10306404908857,p10306404908867,p10306404908113,p10306404862099,p10306404891163,p10306404900929,p10306404907681,p10306404854617,True.intro⟩ (by decide +kernel)

theorem span3210359 {m : ℕ} (lo : 3210359 ≤ m) (hi : m < 3210371) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210359
  · simpa only [same] using at3210359
  · exact False.elim (no_prime_in_gap (start:=3210360) (ds:=[2,7,2,3,2,5,2,59,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210371 : List Entry := [⟨2,22,8,10306481939491⟩,⟨3,6,4,10306481957627⟩,⟨11,4,9,10306481956493⟩,⟨27,10,3,10306481957609⟩,⟨2,23,7,10306481928817⟩,⟨3,15,2,10306481957033⟩,⟨11,18,5,10306481955043⟩,⟨27,7,6,10306481957591⟩]
private theorem at3210371 : Packed 3210371 :=
  packed_of_table table3210371 (by decide +kernel) ⟨p10306481939491,p10306481957627,p10306481956493,p10306481957609,p10306481928817,p10306481957033,p10306481955043,p10306481957591,True.intro⟩ (by decide +kernel)

theorem span3210371 {m : ℕ} (lo : 3210371 ≤ m) (hi : m < 3210413) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210371
  · simpa only [same] using at3210371
  · exact False.elim (no_prime_in_gap (start:=3210372) (ds:=[2,19,2,3,2,109,2,37,2,3,2,11,2,5,2,3,2,7,2,31,2,3,2,5,2,181,2,3,2,293,2,7,2,3,2,71,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
