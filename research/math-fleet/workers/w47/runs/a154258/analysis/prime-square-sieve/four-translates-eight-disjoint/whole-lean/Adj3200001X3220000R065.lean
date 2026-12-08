import AdjacentEightKernel
import Adj3200001X3220000P258
import Adj3200001X3220000P259

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209387 : List Entry := [⟨2,4,2,10300164915767⟩,⟨3,11,6,10300164915619⟩,⟨11,9,5,10300164915721⟩,⟨27,12,4,10300164915643⟩,⟨2,20,13,10300164854717⟩,⟨3,21,10,10300164901801⟩,⟨11,16,3,10300164914789⟩,⟨27,3,8,10300164915353⟩]
private theorem at3209387 : Packed 3209387 :=
  packed_of_table table3209387 (by decide +kernel) ⟨p10300164915767,p10300164915619,p10300164915721,p10300164915643,p10300164854717,p10300164901801,p10300164914789,p10300164915353,True.intro⟩ (by decide +kernel)

theorem span3209387 {m : ℕ} (lo : 3209387 ≤ m) (hi : m < 3209407) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209387
  · simpa only [same] using at3209387
  · exact False.elim (no_prime_in_gap (start:=3209388) (ds:=[2,263,2,3,2,11,2,5,2,3,2,31,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209407 : List Entry := [⟨2,13,8,10300293290977⟩,⟨3,11,3,10300293291559⟩,⟨11,12,7,10300293291347⟩,⟨27,2,6,10300293291611⟩,⟨2,16,2,10300293290663⟩,⟨3,15,5,10300293291017⟩,⟨11,17,9,10300293288907⟩,⟨27,27,10,10300293092233⟩]
private theorem at3209407 : Packed 3209407 :=
  packed_of_table table3209407 (by decide +kernel) ⟨p10300293290977,p10300293291559,p10300293291347,p10300293291611,p10300293290663,p10300293291017,p10300293288907,p10300293092233,True.intro⟩ (by decide +kernel)

theorem span3209407 {m : ℕ} (lo : 3209407 ≤ m) (hi : m < 3209419) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209407
  · simpa only [same] using at3209407
  · exact False.elim (no_prime_in_gap (start:=3209408) (ds:=[2,3,2,1699,2,17,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3209419 : List Entry := [⟨2,8,10,10300370314517⟩,⟨3,3,4,10300370317553⟩,⟨11,15,7,10300370316793⟩,⟨27,7,6,10300370317511⟩,⟨2,10,11,10300370309587⟩,⟨3,14,3,10300370317183⟩,⟨11,4,9,10300370316413⟩,⟨27,18,2,10300370315003⟩]
private theorem at3209419 : Packed 3209419 :=
  packed_of_table table3209419 (by decide +kernel) ⟨p10300370314517,p10300370317553,p10300370316793,p10300370317511,p10300370309587,p10300370317183,p10300370316413,p10300370315003,True.intro⟩ (by decide +kernel)

theorem span3209419 {m : ℕ} (lo : 3209419 ≤ m) (hi : m < 3209431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209419
  · simpa only [same] using at3209419
  · exact False.elim (no_prime_in_gap (start:=3209420) (ds:=[2,3,2,7,2,5,2,3,2,89,2]) (by decide +kernel) (by omega) hi prime)

private def table3209431 : List Entry := [⟨2,7,4,10300447343741⟩,⟨3,3,5,10300447343737⟩,⟨11,10,6,10300447343653⟩,⟨27,6,8,10300447343339⟩,⟨2,16,7,10300447342607⟩,⟨3,19,3,10300447339579⟩,⟨11,9,10,10300447340713⟩,⟨27,20,12,10300447316287⟩]
private theorem at3209431 : Packed 3209431 :=
  packed_of_table table3209431 (by decide +kernel) ⟨p10300447343741,p10300447343737,p10300447343653,p10300447343339,p10300447342607,p10300447339579,p10300447340713,p10300447316287,True.intro⟩ (by decide +kernel)

theorem span3209431 {m : ℕ} (lo : 3209431 ≤ m) (hi : m < 3209441) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209431
  · simpa only [same] using at3209431
  · exact False.elim (no_prime_in_gap (start:=3209432) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209441 : List Entry := [⟨2,11,8,10300511531953⟩,⟨3,10,9,10300511531273⟩,⟨11,2,6,10300511532427⟩,⟨27,18,2,10300511529923⟩,⟨2,17,10,10300511527861⟩,⟨3,3,14,10300511390353⟩,⟨11,12,5,10300511532323⟩,⟨27,4,12,10300511511769⟩]
private theorem at3209441 : Packed 3209441 :=
  packed_of_table table3209441 (by decide +kernel) ⟨p10300511531953,p10300511531273,p10300511532427,p10300511529923,p10300511527861,p10300511390353,p10300511532323,p10300511511769,True.intro⟩ (by decide +kernel)

theorem span3209441 {m : ℕ} (lo : 3209441 ≤ m) (hi : m < 3209449) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209441
  · simpa only [same] using at3209441
  · exact False.elim (no_prime_in_gap (start:=3209442) (ds:=[2,23,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3209449 : List Entry := [⟨2,14,4,10300562883217⟩,⟨3,15,5,10300562882969⟩,⟨11,17,9,10300562880859⟩,⟨27,7,6,10300562883551⟩,⟨2,2,10,10300562880577⟩,⟨3,21,11,10300562864737⟩,⟨11,11,12,10300562862787⟩,⟨27,18,2,10300562881043⟩]
private theorem at3209449 : Packed 3209449 :=
  packed_of_table table3209449 (by decide +kernel) ⟨p10300562883217,p10300562882969,p10300562880859,p10300562883551,p10300562880577,p10300562864737,p10300562862787,p10300562881043,True.intro⟩ (by decide +kernel)

theorem span3209449 {m : ℕ} (lo : 3209449 ≤ m) (hi : m < 3209467) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209449
  · simpa only [same] using at3209449
  · exact False.elim (no_prime_in_gap (start:=3209450) (ds:=[2,3,2,13,2,5,2,3,2,11,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209467 : List Entry := [⟨2,22,4,10300678406371⟩,⟨3,17,3,10300678422491⟩,⟨11,2,9,10300678422943⟩,⟨27,11,6,10300678423963⟩,⟨2,25,7,10300678348897⟩,⟨3,21,13,10300678358857⟩,⟨11,13,12,10300678403131⟩,⟨27,15,5,10300678423481⟩]
private theorem at3209467 : Packed 3209467 :=
  packed_of_table table3209467 (by decide +kernel) ⟨p10300678406371,p10300678422491,p10300678422943,p10300678423963,p10300678348897,p10300678358857,p10300678403131,p10300678423481,True.intro⟩ (by decide +kernel)

theorem span3209467 {m : ℕ} (lo : 3209467 ≤ m) (hi : m < 3209509) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209467
  · simpa only [same] using at3209467
  · exact False.elim (no_prime_in_gap (start:=3209468) (ds:=[2,3,2,1039,2,967,2,3,2,43,2,7,2,3,2,881,2,5,2,3,2,23,2,37,2,3,2,5,2,863,2,3,2,67,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209509 : List Entry := [⟨2,7,4,10300948021061⟩,⟨3,6,7,10300948020907⟩,⟨11,10,3,10300948021033⟩,⟨27,11,9,10300948019863⟩,⟨2,8,5,10300948021037⟩,⟨3,13,6,10300948020787⟩,⟨11,15,10,10300948017457⟩,⟨27,21,8,10300948009721⟩]
private theorem at3209509 : Packed 3209509 :=
  packed_of_table table3209509 (by decide +kernel) ⟨p10300948021061,p10300948020907,p10300948021033,p10300948019863,p10300948021037,p10300948020787,p10300948017457,p10300948009721,True.intro⟩ (by decide +kernel)

theorem span3209509 {m : ℕ} (lo : 3209509 ≤ m) (hi : m < 3209513) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209509
  · simpa only [same] using at3209509
  · exact False.elim (no_prime_in_gap (start:=3209510) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209513 : List Entry := [⟨2,7,4,10300973697149⟩,⟨3,9,2,10300973697137⟩,⟨11,10,6,10300973697061⟩,⟨27,11,3,10300973697103⟩,⟨2,2,8,10300973696729⟩,⟨3,15,10,10300973693537⟩,⟨11,5,12,10300973676439⟩,⟨27,6,7,10300973697019⟩]
private theorem at3209513 : Packed 3209513 :=
  packed_of_table table3209513 (by decide +kernel) ⟨p10300973697149,p10300973697137,p10300973697061,p10300973697103,p10300973696729,p10300973693537,p10300973676439,p10300973697019,True.intro⟩ (by decide +kernel)

theorem span3209513 {m : ℕ} (lo : 3209513 ≤ m) (hi : m < 3209543) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209513
  · simpa only [same] using at3209513
  · exact False.elim (no_prime_in_gap (start:=3209514) (ds:=[2,5,2,3,2,797,2,7,2,3,2,5,2,83,2,3,2,13,2,79,2,3,2,19,2,113,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209543 : List Entry := [⟨2,5,4,10301166268837⟩,⟨3,14,6,10301166268411⟩,⟨11,9,5,10301166268801⟩,⟨27,10,3,10301166268817⟩,⟨2,20,10,10301166259061⟩,⟨3,3,8,10301166268409⟩,⟨11,4,9,10301166267701⟩,⟨27,18,7,10301166266123⟩]
private theorem at3209543 : Packed 3209543 :=
  packed_of_table table3209543 (by decide +kernel) ⟨p10301166268837,p10301166268411,p10301166268801,p10301166268817,p10301166259061,p10301166268409,p10301166267701,p10301166266123,True.intro⟩ (by decide +kernel)

theorem span3209543 {m : ℕ} (lo : 3209543 ≤ m) (hi : m < 3209561) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209543
  · simpa only [same] using at3209543
  · exact False.elim (no_prime_in_gap (start:=3209544) (ds:=[2,5,2,3,2,7,2,157,2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
