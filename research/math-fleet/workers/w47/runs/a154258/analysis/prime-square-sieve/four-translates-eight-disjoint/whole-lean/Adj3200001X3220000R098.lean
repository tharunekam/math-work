import AdjacentEightKernel
import Adj3200001X3220000P285
import Adj3200001X3220000P286

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214417 : List Entry := [⟨2,2,8,10332476649449⟩,⟨3,5,3,10332476649883⟩,⟨11,15,11,10332476641369⟩,⟨27,10,6,10332476649797⟩,⟨2,16,10,10332476645879⟩,⟨3,9,7,10332476649689⟩,⟨11,19,12,10332476624983⟩,⟨27,12,4,10332476649763⟩]
private theorem at3214417 : Packed 3214417 :=
  packed_of_table table3214417 (by decide +kernel) ⟨p10332476649449,p10332476649883,p10332476641369,p10332476649797,p10332476645879,p10332476649689,p10332476624983,p10332476649763,True.intro⟩ (by decide +kernel)

theorem span3214417 {m : ℕ} (lo : 3214417 ≤ m) (hi : m < 3214423) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214417
  · simpa only [same] using at3214417
  · exact False.elim (no_prime_in_gap (start:=3214418) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214423 : List Entry := [⟨2,4,2,10332515222927⟩,⟨3,15,11,10332515214401⟩,⟨11,9,7,10332515222737⟩,⟨27,16,12,10332515201233⟩,⟨2,17,8,10332515220893⟩,⟨3,23,3,10332515194271⟩,⟨11,18,5,10332515220331⟩,⟨27,21,13,10332515157721⟩]
private theorem at3214423 : Packed 3214423 :=
  packed_of_table table3214423 (by decide +kernel) ⟨p10332515222927,p10332515214401,p10332515222737,p10332515201233,p10332515220893,p10332515194271,p10332515220331,p10332515157721,True.intro⟩ (by decide +kernel)

theorem span3214423 {m : ℕ} (lo : 3214423 ≤ m) (hi : m < 3214427) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214423
  · simpa only [same] using at3214423
  · exact False.elim (no_prime_in_gap (start:=3214424) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214427 : List Entry := [⟨2,17,8,10332540936293⟩,⟨3,14,3,10332540937951⟩,⟨11,15,7,10332540937561⟩,⟨27,13,9,10332540936967⟩,⟨2,19,4,10332540934141⟩,⟨3,9,10,10332540935273⟩,⟨11,16,6,10332540937289⟩,⟨27,6,11,10332540930427⟩]
private theorem at3214427 : Packed 3214427 :=
  packed_of_table table3214427 (by decide +kernel) ⟨p10332540936293,p10332540937951,p10332540937561,p10332540936967,p10332540934141,p10332540935273,p10332540937289,p10332540930427,True.intro⟩ (by decide +kernel)

theorem span3214427 {m : ℕ} (lo : 3214427 ≤ m) (hi : m < 3214433) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214427
  · simpa only [same] using at3214427
  · exact False.elim (no_prime_in_gap (start:=3214428) (ds:=[2,1493,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214433 : List Entry := [⟨2,10,4,10332579511427⟩,⟨3,6,5,10332579511459⟩,⟨11,9,7,10332579511297⟩,⟨27,2,6,10332579511451⟩,⟨2,13,8,10332579510817⟩,⟨3,17,9,10332579508739⟩,⟨11,18,10,10332579505891⟩,⟨27,8,12,10332579490759⟩]
private theorem at3214433 : Packed 3214433 :=
  packed_of_table table3214433 (by decide +kernel) ⟨p10332579511427,p10332579511459,p10332579511297,p10332579511451,p10332579510817,p10332579508739,p10332579505891,p10332579490759,True.intro⟩ (by decide +kernel)

theorem span3214433 {m : ℕ} (lo : 3214433 ≤ m) (hi : m < 3214451) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214433
  · simpa only [same] using at3214433
  · exact False.elim (no_prime_in_gap (start:=3214434) (ds:=[2,5,2,3,2,19,2,41,2,3,2,5,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214451 : List Entry := [⟨2,2,7,10332695231233⟩,⟨3,6,4,10332695231387⟩,⟨11,10,6,10332695231293⟩,⟨27,18,5,10332695228819⟩,⟨2,7,11,10332695223469⟩,⟨3,11,9,10332695230159⟩,⟨11,12,2,10332695231267⟩,⟨27,29,12,10332694696463⟩]
private theorem at3214451 : Packed 3214451 :=
  packed_of_table table3214451 (by decide +kernel) ⟨p10332695231233,p10332695231387,p10332695231293,p10332695228819,p10332695223469,p10332695230159,p10332695231267,p10332694696463,True.intro⟩ (by decide +kernel)

theorem span3214451 {m : ℕ} (lo : 3214451 ≤ m) (hi : m < 3214481) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214451
  · simpa only [same] using at3214451
  · exact False.elim (no_prime_in_gap (start:=3214452) (ds:=[2,11,2,3,2,23,2,67,2,3,2,7,2,5,2,3,2,953,2,13,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214481 : List Entry := [⟨2,10,5,10332888099283⟩,⟨3,9,2,10332888099329⟩,⟨11,18,4,10332888096779⟩,⟨27,7,9,10332888098219⟩,⟨2,5,8,10332888098917⟩,⟨3,13,6,10332888099067⟩,⟨11,20,3,10332888092603⟩,⟨27,19,12,10332888074471⟩]
private theorem at3214481 : Packed 3214481 :=
  packed_of_table table3214481 (by decide +kernel) ⟨p10332888099283,p10332888099329,p10332888096779,p10332888098219,p10332888098917,p10332888099067,p10332888092603,p10332888074471,True.intro⟩ (by decide +kernel)

theorem span3214481 {m : ℕ} (lo : 3214481 ≤ m) (hi : m < 3214487) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214481
  · simpa only [same] using at3214481
  · exact False.elim (no_prime_in_gap (start:=3214482) (ds:=[2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214487 : List Entry := [⟨2,10,7,10332926672947⟩,⟨3,6,10,10332926670139⟩,⟨11,3,8,10332926672737⟩,⟨27,13,9,10332926671807⟩,⟨2,4,13,10332926618879⟩,⟨3,22,6,10332926655397⟩,⟨11,20,3,10332926666411⟩,⟨27,18,11,10332926662691⟩]
private theorem at3214487 : Packed 3214487 :=
  packed_of_table table3214487 (by decide +kernel) ⟨p10332926672947,p10332926670139,p10332926672737,p10332926671807,p10332926618879,p10332926655397,p10332926666411,p10332926662691,True.intro⟩ (by decide +kernel)

theorem span3214487 {m : ℕ} (lo : 3214487 ≤ m) (hi : m < 3214489) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214487
  · simpa only [same] using at3214487
  · exact False.elim (no_prime_in_gap (start:=3214488) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214489 : List Entry := [⟨2,8,5,10332939531077⟩,⟨3,13,6,10332939530827⟩,⟨11,3,8,10332939530689⟩,⟨27,5,9,10332939529987⟩,⟨2,10,2,10332939531067⟩,⟨3,6,10,10332939528091⟩,⟨11,11,12,10332939510307⟩,⟨27,19,3,10332939526963⟩]
private theorem at3214489 : Packed 3214489 :=
  packed_of_table table3214489 (by decide +kernel) ⟨p10332939531077,p10332939530827,p10332939530689,p10332939529987,p10332939531067,p10332939528091,p10332939510307,p10332939526963,True.intro⟩ (by decide +kernel)

theorem span3214489 {m : ℕ} (lo : 3214489 ≤ m) (hi : m < 3214493) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214489
  · simpa only [same] using at3214489
  · exact False.elim (no_prime_in_gap (start:=3214490) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214493 : List Entry := [⟨2,4,2,10332965247047⟩,⟨3,10,3,10332965246993⟩,⟨11,17,9,10332965244307⟩,⟨27,7,6,10332965246999⟩,⟨2,2,7,10332965246881⟩,⟨3,18,5,10332965244443⟩,⟨11,9,10,10332965244001⟩,⟨27,24,8,10332965200267⟩]
private theorem at3214493 : Packed 3214493 :=
  packed_of_table table3214493 (by decide +kernel) ⟨p10332965247047,p10332965246993,p10332965244307,p10332965246999,p10332965246881,p10332965244443,p10332965244001,p10332965200267,True.intro⟩ (by decide +kernel)

theorem span3214493 {m : ℕ} (lo : 3214493 ≤ m) (hi : m < 3214499) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214493
  · simpa only [same] using at3214493
  · exact False.elim (no_prime_in_gap (start:=3214494) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214499 : List Entry := [⟨2,7,2,10333003820989⟩,⟨3,6,4,10333003820987⟩,⟨11,3,8,10333003820569⟩,⟨27,13,9,10333003819639⟩,⟨2,2,5,10333003820977⟩,⟨3,11,3,10333003820911⟩,⟨11,15,10,10333003817377⟩,⟨27,21,7,10333003809913⟩]
private theorem at3214499 : Packed 3214499 :=
  packed_of_table table3214499 (by decide +kernel) ⟨p10333003820989,p10333003820987,p10333003820569,p10333003819639,p10333003820977,p10333003820911,p10333003817377,p10333003809913,True.intro⟩ (by decide +kernel)

theorem span3214499 {m : ℕ} (lo : 3214499 ≤ m) (hi : m < 3214529) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214499
  · simpa only [same] using at3214499
  · exact False.elim (no_prime_in_gap (start:=3214500) (ds:=[2,1303,2,3,2,5,2,83,2,3,2,113,2,17,2,3,2,61,2,7,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
