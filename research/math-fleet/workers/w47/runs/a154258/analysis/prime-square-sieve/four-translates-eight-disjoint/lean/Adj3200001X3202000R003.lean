import AdjacentEightKernel
import Adj3200001X3202000P032
import Adj3200001X3202000P033

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3200333 : List Entry := [⟨2,2,4,10242131310881⟩,⟨3,9,5,10242131310833⟩,⟨11,10,6,10242131310781⟩,⟨27,6,7,10242131310739⟩,⟨2,17,8,10242131308853⟩,⟨3,3,11,10242131302969⟩,⟨11,14,12,10242131289787⟩,⟨27,7,9,10242131309747⟩]
private theorem at3200333 : Packed 3200333 :=
  packed_of_table table3200333 (by decide +kernel) ⟨p10242131310881,p10242131310833,p10242131310781,p10242131310739,p10242131308853,p10242131302969,p10242131289787,p10242131309747,True.intro⟩ (by decide +kernel)

theorem span3200333 {m : ℕ} (lo : 3200333 ≤ m) (hi : m < 3200339) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200333
  · simpa only [same] using at3200333
  · exact False.elim (no_prime_in_gap (start:=3200334) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200339 : List Entry := [⟨2,2,4,10242169714913⟩,⟨3,6,5,10242169714891⟩,⟨11,9,7,10242169714729⟩,⟨27,11,9,10242169713703⟩,⟨2,5,8,10242169714477⟩,⟨3,21,2,10242169703977⟩,⟨11,17,6,10242169713271⟩,⟨27,15,10,10242169711313⟩]
private theorem at3200339 : Packed 3200339 :=
  packed_of_table table3200339 (by decide +kernel) ⟨p10242169714913,p10242169714891,p10242169714729,p10242169713703,p10242169714477,p10242169703977,p10242169713271,p10242169711313,True.intro⟩ (by decide +kernel)

theorem span3200339 {m : ℕ} (lo : 3200339 ≤ m) (hi : m < 3200357) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200339
  · simpa only [same] using at3200339
  · exact False.elim (no_prime_in_gap (start:=3200340) (ds:=[2,19,2,3,2,5,2,31,2,3,2,7,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200357 : List Entry := [⟨2,7,2,10242284927437⟩,⟨3,15,5,10242284926817⟩,⟨11,4,9,10242284926301⟩,⟨27,6,11,10242284919547⟩,⟨2,13,4,10242284927209⟩,⟨3,21,7,10242284916337⟩,⟨11,20,6,10242284920631⟩,⟨27,16,12,10242284905753⟩]
private theorem at3200357 : Packed 3200357 :=
  packed_of_table table3200357 (by decide +kernel) ⟨p10242284927437,p10242284926817,p10242284926301,p10242284919547,p10242284927209,p10242284916337,p10242284920631,p10242284905753,True.intro⟩ (by decide +kernel)

theorem span3200357 {m : ℕ} (lo : 3200357 ≤ m) (hi : m < 3200359) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200357
  · simpa only [same] using at3200357
  · exact False.elim (no_prime_in_gap (start:=3200358) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3200359 : List Entry := [⟨2,8,5,10242297728837⟩,⟨3,12,4,10242297728731⟩,⟨11,2,6,10242297728827⟩,⟨27,14,3,10242297728527⟩,⟨2,7,7,10242297728701⟩,⟨3,5,9,10242297727723⟩,⟨11,11,12,10242297708067⟩,⟨27,6,11,10242297720979⟩]
private theorem at3200359 : Packed 3200359 :=
  packed_of_table table3200359 (by decide +kernel) ⟨p10242297728837,p10242297728731,p10242297728827,p10242297728527,p10242297728701,p10242297727723,p10242297708067,p10242297720979,True.intro⟩ (by decide +kernel)

theorem span3200359 {m : ℕ} (lo : 3200359 ≤ m) (hi : m < 3200363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200359
  · simpa only [same] using at3200359
  · exact False.elim (no_prime_in_gap (start:=3200360) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200363 : List Entry := [⟨2,10,7,10242323331547⟩,⟨3,6,5,10242323331739⟩,⟨11,3,8,10242323331337⟩,⟨27,2,6,10242323331731⟩,⟨2,4,11,10242323323847⟩,⟨3,15,10,10242323328137⟩,⟨11,19,12,10242323306863⟩,⟨27,18,2,10242323329211⟩]
private theorem at3200363 : Packed 3200363 :=
  packed_of_table table3200363 (by decide +kernel) ⟨p10242323331547,p10242323331739,p10242323331337,p10242323331731,p10242323323847,p10242323328137,p10242323306863,p10242323329211,True.intro⟩ (by decide +kernel)

theorem span3200363 {m : ℕ} (lo : 3200363 ≤ m) (hi : m < 3200383) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200363
  · simpa only [same] using at3200363
  · exact False.elim (no_prime_in_gap (start:=3200364) (ds:=[2,5,2,3,2,17,2,47,2,3,2,5,2,1777,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3200383 : List Entry := [⟨2,2,4,10242451346681⟩,⟨3,9,2,10242451346657⟩,⟨11,15,7,10242451345921⟩,⟨27,11,6,10242451346563⟩,⟨2,26,8,10242451224857⟩,⟨3,21,10,10242451332721⟩,⟨11,13,12,10242451325731⟩,⟨27,17,9,10242451343963⟩]
private theorem at3200383 : Packed 3200383 :=
  packed_of_table table3200383 (by decide +kernel) ⟨p10242451346681,p10242451346657,p10242451345921,p10242451346563,p10242451224857,p10242451332721,p10242451325731,p10242451343963,True.intro⟩ (by decide +kernel)

theorem span3200383 {m : ℕ} (lo : 3200383 ≤ m) (hi : m < 3200401) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200383
  · simpa only [same] using at3200383
  · exact False.elim (no_prime_in_gap (start:=3200384) (ds:=[2,3,2,101,2,37,2,3,2,7,2,5,2,3,2,1601,2]) (by decide +kernel) (by omega) hi prime)

private def table3200401 : List Entry := [⟨2,13,4,10242566560561⟩,⟨3,6,5,10242566560771⟩,⟨11,8,6,10242566560727⟩,⟨27,22,3,10242566543113⟩,⟨2,7,8,10242566560349⟩,⟨3,18,2,10242566558219⟩,⟨11,4,9,10242566559653⟩,⟨27,3,13,10242566506537⟩]
private theorem at3200401 : Packed 3200401 :=
  packed_of_table table3200401 (by decide +kernel) ⟨p10242566560561,p10242566560771,p10242566560727,p10242566543113,p10242566560349,p10242566558219,p10242566559653,p10242566506537,True.intro⟩ (by decide +kernel)

theorem span3200401 {m : ℕ} (lo : 3200401 ≤ m) (hi : m < 3200413) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200401
  · simpa only [same] using at3200401
  · exact False.elim (no_prime_in_gap (start:=3200402) (ds:=[2,3,2,5,2,7,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3200413 : List Entry := [⟨2,7,4,10242643370549⟩,⟨3,9,5,10242643370513⟩,⟨11,16,9,10242643368437⟩,⟨27,15,10,10242643366961⟩,⟨2,8,7,10242643370381⟩,⟨3,14,3,10242643370191⟩,⟨11,25,6,10242643295491⟩,⟨27,3,11,10242643362673⟩]
private theorem at3200413 : Packed 3200413 :=
  packed_of_table table3200413 (by decide +kernel) ⟨p10242643370549,p10242643370513,p10242643368437,p10242643366961,p10242643370381,p10242643370191,p10242643295491,p10242643362673,True.intro⟩ (by decide +kernel)

theorem span3200413 {m : ℕ} (lo : 3200413 ≤ m) (hi : m < 3200423) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200413
  · simpa only [same] using at3200413
  · exact False.elim (no_prime_in_gap (start:=3200414) (ds:=[2,3,2,11,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200423 : List Entry := [⟨2,4,2,10242707378927⟩,⟨3,5,6,10242707378863⟩,⟨11,15,7,10242707378161⟩,⟨27,6,8,10242707378507⟩,⟨2,2,4,10242707378921⟩,⟨3,18,5,10242707376323⟩,⟨11,20,9,10242707371019⟩,⟨27,19,3,10242707374771⟩]
private theorem at3200423 : Packed 3200423 :=
  packed_of_table table3200423 (by decide +kernel) ⟨p10242707378927,p10242707378863,p10242707378161,p10242707378507,p10242707378921,p10242707376323,p10242707371019,p10242707374771,True.intro⟩ (by decide +kernel)

theorem span3200423 {m : ℕ} (lo : 3200423 ≤ m) (hi : m < 3200429) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200423
  · simpa only [same] using at3200423
  · exact False.elim (no_prime_in_gap (start:=3200424) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200429 : List Entry := [⟨2,7,4,10242745784021⟩,⟨3,6,7,10242745783867⟩,⟨11,15,8,10242745783001⟩,⟨27,2,6,10242745784003⟩,⟨2,8,5,10242745783997⟩,⟨3,3,10,10242745781017⟩,⟨11,16,9,10242745781909⟩,⟨27,9,11,10242745776113⟩]
private theorem at3200429 : Packed 3200429 :=
  packed_of_table table3200429 (by decide +kernel) ⟨p10242745784021,p10242745783867,p10242745783001,p10242745784003,p10242745783997,p10242745781017,p10242745781909,p10242745776113,True.intro⟩ (by decide +kernel)

theorem span3200429 {m : ℕ} (lo : 3200429 ≤ m) (hi : m < 3200443) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200429
  · simpa only [same] using at3200429
  · exact False.elim (no_prime_in_gap (start:=3200430) (ds:=[2,13,2,3,2,5,2,17,2,3,2,1481,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
