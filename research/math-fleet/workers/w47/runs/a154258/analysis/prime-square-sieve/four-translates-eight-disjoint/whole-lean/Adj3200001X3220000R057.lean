import AdjacentEightKernel
import Adj3200001X3220000P251
import Adj3200001X3220000P252

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208327 : List Entry := [⟨2,10,4,10293362138867⟩,⟨3,15,7,10293362138153⟩,⟨11,20,6,10293362132111⟩,⟨27,7,9,10293362137787⟩,⟨2,11,8,10293362138401⟩,⟨3,3,13,10293362084641⟩,⟨11,13,12,10293362117971⟩,⟨27,6,10,10293362135923⟩]
private theorem at3208327 : Packed 3208327 :=
  packed_of_table table3208327 (by decide +kernel) ⟨p10293362138867,p10293362138153,p10293362132111,p10293362137787,p10293362138401,p10293362084641,p10293362117971,p10293362135923,True.intro⟩ (by decide +kernel)

theorem span3208327 {m : ℕ} (lo : 3208327 ≤ m) (hi : m < 3208333) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208327
  · simpa only [same] using at3208327
  · exact False.elim (no_prime_in_gap (start:=3208328) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3208333 : List Entry := [⟨2,10,7,10293400638667⟩,⟨3,5,3,10293400638883⟩,⟨11,7,9,10293400637731⟩,⟨27,9,2,10293400638881⟩,⟨2,16,5,10293400637879⟩,⟨3,11,6,10293400638739⟩,⟨11,13,12,10293400617931⟩,⟨27,3,8,10293400638473⟩]
private theorem at3208333 : Packed 3208333 :=
  packed_of_table table3208333 (by decide +kernel) ⟨p10293400638667,p10293400638883,p10293400637731,p10293400638881,p10293400637879,p10293400638739,p10293400617931,p10293400638473,True.intro⟩ (by decide +kernel)

theorem span3208333 {m : ℕ} (lo : 3208333 ≤ m) (hi : m < 3208343) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208333
  · simpa only [same] using at3208333
  · exact False.elim (no_prime_in_gap (start:=3208334) (ds:=[2,3,2,11,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208343 : List Entry := [⟨2,13,8,10293464804977⟩,⟨3,9,5,10293464805593⟩,⟨11,17,3,10293464804059⟩,⟨27,14,12,10293464784563⟩,⟨2,16,10,10293464801639⟩,⟨3,11,6,10293464805499⟩,⟨11,2,15,10293464433559⟩,⟨27,6,13,10293464751379⟩]
private theorem at3208343 : Packed 3208343 :=
  packed_of_table table3208343 (by decide +kernel) ⟨p10293464804977,p10293464805593,p10293464804059,p10293464784563,p10293464801639,p10293464805499,p10293464433559,p10293464751379,True.intro⟩ (by decide +kernel)

theorem span3208343 {m : ℕ} (lo : 3208343 ≤ m) (hi : m < 3208351) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208343
  · simpa only [same] using at3208343
  · exact False.elim (no_prime_in_gap (start:=3208344) (ds:=[2,5,2,3,2,1367,2]) (by decide +kernel) (by omega) hi prime)

private def table3208351 : List Entry := [⟨2,4,2,10293516139199⟩,⟨3,3,7,10293516139033⟩,⟨11,18,10,10293516133603⟩,⟨27,19,3,10293516135043⟩,⟨2,8,5,10293516139157⟩,⟨3,17,6,10293516137543⟩,⟨11,24,11,10293516084923⟩,⟨27,21,8,10293516127841⟩]
private theorem at3208351 : Packed 3208351 :=
  packed_of_table table3208351 (by decide +kernel) ⟨p10293516139199,p10293516139033,p10293516133603,p10293516135043,p10293516139157,p10293516137543,p10293516084923,p10293516127841,True.intro⟩ (by decide +kernel)

theorem span3208351 {m : ℕ} (lo : 3208351 ≤ m) (hi : m < 3208367) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208351
  · simpa only [same] using at3208351
  · exact False.elim (no_prime_in_gap (start:=3208352) (ds:=[2,3,2,5,2,29,2,3,2,13,2,269,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208367 : List Entry := [⟨2,11,4,10293618806593⟩,⟨3,14,3,10293618806311⟩,⟨11,16,6,10293618805649⟩,⟨27,2,9,10293618805559⟩,⟨2,20,5,10293618799901⟩,⟨3,15,7,10293618805913⟩,⟨11,9,10,10293618803641⟩,⟨27,18,11,10293618796211⟩]
private theorem at3208367 : Packed 3208367 :=
  packed_of_table table3208367 (by decide +kernel) ⟨p10293618806593,p10293618806311,p10293618805649,p10293618805559,p10293618799901,p10293618805913,p10293618803641,p10293618796211,True.intro⟩ (by decide +kernel)

theorem span3208367 {m : ℕ} (lo : 3208367 ≤ m) (hi : m < 3208379) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208367
  · simpa only [same] using at3208367
  · exact False.elim (no_prime_in_gap (start:=3208368) (ds:=[2,271,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208379 : List Entry := [⟨2,2,8,10293695807201⟩,⟨3,6,4,10293695807627⟩,⟨11,10,6,10293695807533⟩,⟨27,14,3,10293695807287⟩,⟨2,17,5,10293695806021⟩,⟨3,15,2,10293695807033⟩,⟨11,7,9,10293695806483⟩,⟨27,21,10,10293695793697⟩]
private theorem at3208379 : Packed 3208379 :=
  packed_of_table table3208379 (by decide +kernel) ⟨p10293695807201,p10293695807627,p10293695807533,p10293695807287,p10293695806021,p10293695807033,p10293695806483,p10293695793697,True.intro⟩ (by decide +kernel)

theorem span3208379 {m : ℕ} (lo : 3208379 ≤ m) (hi : m < 3208399) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208379
  · simpa only [same] using at3208379
  · exact False.elim (no_prime_in_gap (start:=3208380) (ds:=[2,11,2,3,2,5,2,7,2,3,2,383,2,17,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3208399 : List Entry := [⟨2,2,4,10293824143193⟩,⟨3,3,10,10293824140177⟩,⟨11,10,6,10293824143093⟩,⟨27,18,2,10293824140643⟩,⟨2,8,5,10293824143157⟩,⟨3,14,12,10293824122091⟩,⟨11,9,8,10293824142737⟩,⟨27,6,11,10293824135299⟩]
private theorem at3208399 : Packed 3208399 :=
  packed_of_table table3208399 (by decide +kernel) ⟨p10293824143193,p10293824140177,p10293824143093,p10293824140643,p10293824143157,p10293824122091,p10293824142737,p10293824135299,True.intro⟩ (by decide +kernel)

theorem span3208399 {m : ℕ} (lo : 3208399 ≤ m) (hi : m < 3208421) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208399
  · simpa only [same] using at3208399
  · exact False.elim (no_prime_in_gap (start:=3208400) (ds:=[2,3,2,11,2,5,2,3,2,113,2,1123,2,3,2,5,2,61,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208421 : List Entry := [⟨2,7,7,10293965313061⟩,⟨3,6,5,10293965313211⟩,⟨11,9,4,10293965313209⟩,⟨27,5,6,10293965313199⟩,⟨2,13,8,10293965312569⟩,⟨3,18,2,10293965310659⟩,⟨11,10,3,10293965313193⟩,⟨27,11,9,10293965312023⟩]
private theorem at3208421 : Packed 3208421 :=
  packed_of_table table3208421 (by decide +kernel) ⟨p10293965313061,p10293965313211,p10293965313209,p10293965313199,p10293965312569,p10293965310659,p10293965313193,p10293965312023,True.intro⟩ (by decide +kernel)

theorem span3208421 {m : ℕ} (lo : 3208421 ≤ m) (hi : m < 3208451) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208421
  · simpa only [same] using at3208421
  · exact False.elim (no_prime_in_gap (start:=3208422) (ds:=[2,73,2,3,2,17,2,7,2,3,2,241,2,5,2,3,2,13,2,421,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208451 : List Entry := [⟨2,4,2,10294157819399⟩,⟨3,2,6,10294157819339⟩,⟨11,3,8,10294157818969⟩,⟨27,6,7,10294157819251⟩,⟨2,14,4,10294157819017⟩,⟨3,13,3,10294157819167⟩,⟨11,9,10,10294157816353⟩,⟨27,15,14,10294157676689⟩]
private theorem at3208451 : Packed 3208451 :=
  packed_of_table table3208451 (by decide +kernel) ⟨p10294157819399,p10294157819339,p10294157818969,p10294157819251,p10294157819017,p10294157819167,p10294157816353,p10294157676689,True.intro⟩ (by decide +kernel)

theorem span3208451 {m : ℕ} (lo : 3208451 ≤ m) (hi : m < 3208453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208451
  · simpa only [same] using at3208451
  · exact False.elim (no_prime_in_gap (start:=3208452) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208453 : List Entry := [⟨2,7,7,10294170653029⟩,⟨3,5,3,10294170653203⟩,⟨11,9,5,10294170653161⟩,⟨27,2,6,10294170653171⟩,⟨2,22,4,10294170635491⟩,⟨3,11,9,10294170651967⟩,⟨11,19,12,10294170628303⟩,⟨27,3,11,10294170645313⟩]
private theorem at3208453 : Packed 3208453 :=
  packed_of_table table3208453 (by decide +kernel) ⟨p10294170653029,p10294170653203,p10294170653161,p10294170653171,p10294170635491,p10294170651967,p10294170628303,p10294170645313,True.intro⟩ (by decide +kernel)

theorem span3208453 {m : ℕ} (lo : 3208453 ≤ m) (hi : m < 3208459) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208453
  · simpa only [same] using at3208453
  · exact False.elim (no_prime_in_gap (start:=3208454) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
