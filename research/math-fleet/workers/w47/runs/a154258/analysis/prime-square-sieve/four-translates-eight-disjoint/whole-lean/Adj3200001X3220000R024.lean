import AdjacentEightKernel
import Adj3200001X3220000P224
import Adj3200001X3220000P225

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203281 : List Entry := [⟨2,7,7,10261009164781⟩,⟨3,6,4,10261009164947⟩,⟨11,3,8,10261009164529⟩,⟨27,15,5,10261009164353⟩,⟨2,28,10,10261008844127⟩,⟨3,11,6,10261009164811⟩,⟨11,16,9,10261009162829⟩,⟨27,21,11,10261009146121⟩]
private theorem at3203281 : Packed 3203281 :=
  packed_of_table table3203281 (by decide +kernel) ⟨p10261009164781,p10261009164947,p10261009164529,p10261009164353,p10261008844127,p10261009164811,p10261009162829,p10261009146121,True.intro⟩ (by decide +kernel)

theorem span3203281 {m : ℕ} (lo : 3203281 ≤ m) (hi : m < 3203309) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203281
  · simpa only [same] using at3203281
  · exact False.elim (no_prime_in_gap (start:=3203282) (ds:=[2,3,2,5,2,59,2,3,2,7,2,17,2,3,2,647,2,11,2,3,2,199,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203309 : List Entry := [⟨2,14,4,10261188549097⟩,⟨3,7,3,10261188549467⟩,⟨11,9,5,10261188549433⟩,⟨27,18,2,10261188546923⟩,⟨2,17,13,10261188493597⟩,⟨3,12,8,10261188548899⟩,⟨11,8,6,10261188549407⟩,⟨27,3,10,10261188546481⟩]
private theorem at3203309 : Packed 3203309 :=
  packed_of_table table3203309 (by decide +kernel) ⟨p10261188549097,p10261188549467,p10261188549433,p10261188546923,p10261188493597,p10261188548899,p10261188549407,p10261188546481,True.intro⟩ (by decide +kernel)

theorem span3203309 {m : ℕ} (lo : 3203309 ≤ m) (hi : m < 3203339) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203309
  · simpa only [same] using at3203309
  · exact False.elim (no_prime_in_gap (start:=3203310) (ds:=[2,29,2,3,2,5,2,13,2,3,2,11,2,31,2,3,2,17,2,971,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203339 : List Entry := [⟨2,10,4,10261380748859⟩,⟨3,9,2,10261380748889⟩,⟨11,12,5,10261380748763⟩,⟨27,13,3,10261380748711⟩,⟨2,5,8,10261380748477⟩,⟨3,14,6,10261380748483⟩,⟨11,4,9,10261380747773⟩,⟨27,15,10,10261380745313⟩]
private theorem at3203339 : Packed 3203339 :=
  packed_of_table table3203339 (by decide +kernel) ⟨p10261380748859,p10261380748889,p10261380748763,p10261380748711,p10261380748477,p10261380748483,p10261380747773,p10261380745313,True.intro⟩ (by decide +kernel)

theorem span3203339 {m : ℕ} (lo : 3203339 ≤ m) (hi : m < 3203341) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203339
  · simpa only [same] using at3203339
  · exact False.elim (no_prime_in_gap (start:=3203340) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203341 : List Entry := [⟨2,5,4,10261393562269⟩,⟨3,21,5,10261393551313⟩,⟨11,9,2,10261393562257⟩,⟨27,12,8,10261393561723⟩,⟨2,4,7,10261393562111⟩,⟨3,23,6,10261393533563⟩,⟨11,16,3,10261393561301⟩,⟨27,11,9,10261393561063⟩]
private theorem at3203341 : Packed 3203341 :=
  packed_of_table table3203341 (by decide +kernel) ⟨p10261393562269,p10261393551313,p10261393562257,p10261393561723,p10261393562111,p10261393533563,p10261393561301,p10261393561063,True.intro⟩ (by decide +kernel)

theorem span3203341 {m : ℕ} (lo : 3203341 ≤ m) (hi : m < 3203353) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203341
  · simpa only [same] using at3203341
  · exact False.elim (no_prime_in_gap (start:=3203342) (ds:=[2,3,2,5,2,7,2,3,2,149,2]) (by decide +kernel) (by omega) hi prime)

private def table3203353 : List Entry := [⟨2,20,14,10261470293717⟩,⟨3,6,2,10261470442603⟩,⟨11,12,5,10261470442451⟩,⟨27,15,10,10261470439001⟩,⟨2,28,11,10261470116879⟩,⟨3,5,12,10261470421871⟩,⟨11,18,4,10261470440027⟩,⟨27,19,6,10261470438391⟩]
private theorem at3203353 : Packed 3203353 :=
  packed_of_table table3203353 (by decide +kernel) ⟨p10261470293717,p10261470442603,p10261470442451,p10261470439001,p10261470116879,p10261470421871,p10261470440027,p10261470438391,True.intro⟩ (by decide +kernel)

theorem span3203353 {m : ℕ} (lo : 3203353 ≤ m) (hi : m < 3203359) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203353
  · simpa only [same] using at3203353
  · exact False.elim (no_prime_in_gap (start:=3203354) (ds:=[2,3,2,359,2]) (by decide +kernel) (by omega) hi prime)

private def table3203359 : List Entry := [⟨2,4,2,10261508882879⟩,⟨3,3,8,10261508882441⟩,⟨11,15,7,10261508882113⟩,⟨27,7,6,10261508882831⟩,⟨2,10,5,10261508882803⟩,⟨3,14,12,10261508861771⟩,⟨11,9,10,10261508879833⟩,⟨27,6,13,10261508828611⟩]
private theorem at3203359 : Packed 3203359 :=
  packed_of_table table3203359 (by decide +kernel) ⟨p10261508882879,p10261508882441,p10261508882113,p10261508882831,p10261508882803,p10261508861771,p10261508879833,p10261508828611,True.intro⟩ (by decide +kernel)

theorem span3203359 {m : ℕ} (lo : 3203359 ≤ m) (hi : m < 3203407) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203359
  · simpa only [same] using at3203359
  · exact False.elim (no_prime_in_gap (start:=3203360) (ds:=[2,3,2,1499,2,5,2,3,2,13,2,23,2,3,2,5,2,89,2,3,2,19,2,439,2,3,2,11,2,7,2,3,2,397,2,5,2,3,2,659,2,109,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203407 : List Entry := [⟨2,5,4,10261816407637⟩,⟨3,10,6,10261816407533⟩,⟨11,16,9,10261816405517⟩,⟨27,6,10,10261816404643⟩,⟨2,11,8,10261816407121⟩,⟨3,9,7,10261816407449⟩,⟨11,2,12,10261816386923⟩,⟨27,26,3,10261816286279⟩]
private theorem at3203407 : Packed 3203407 :=
  packed_of_table table3203407 (by decide +kernel) ⟨p10261816407637,p10261816407533,p10261816405517,p10261816404643,p10261816407121,p10261816407449,p10261816386923,p10261816286279,True.intro⟩ (by decide +kernel)

theorem span3203407 {m : ℕ} (lo : 3203407 ≤ m) (hi : m < 3203411) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203407
  · simpa only [same] using at3203407
  · exact False.elim (no_prime_in_gap (start:=3203408) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203411 : List Entry := [⟨2,17,5,10261842033301⟩,⟨3,6,4,10261842034907⟩,⟨11,2,6,10261842034867⟩,⟨27,13,3,10261842034711⟩,⟨2,23,14,10261841864137⟩,⟨3,9,7,10261842034721⟩,⟨11,7,9,10261842033763⟩,⟨27,18,2,10261842032363⟩]
private theorem at3203411 : Packed 3203411 :=
  packed_of_table table3203411 (by decide +kernel) ⟨p10261842033301,p10261842034907,p10261842034867,p10261842034711,p10261841864137,p10261842034721,p10261842033763,p10261842032363,True.intro⟩ (by decide +kernel)

theorem span3203411 {m : ℕ} (lo : 3203411 ≤ m) (hi : m < 3203413) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203411
  · simpa only [same] using at3203411
  · exact False.elim (no_prime_in_gap (start:=3203412) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203413 : List Entry := [⟨2,7,4,10261854848549⟩,⟨3,5,3,10261854848563⟩,⟨11,9,5,10261854848521⟩,⟨27,13,6,10261854848299⟩,⟨2,17,10,10261854843949⟩,⟨3,3,8,10261854848129⟩,⟨11,15,2,10261854847969⟩,⟨27,18,7,10261854845843⟩]
private theorem at3203413 : Packed 3203413 :=
  packed_of_table table3203413 (by decide +kernel) ⟨p10261854848549,p10261854848563,p10261854848521,p10261854848299,p10261854843949,p10261854848129,p10261854847969,p10261854845843,True.intro⟩ (by decide +kernel)

theorem span3203413 {m : ℕ} (lo : 3203413 ≤ m) (hi : m < 3203443) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203413
  · simpa only [same] using at3203413
  · exact False.elim (no_prime_in_gap (start:=3203414) (ds:=[2,3,2,7,2,19,2,3,2,37,2,5,2,3,2,17,2,7,2,3,2,5,2,113,2,3,2,173,2]) (by decide +kernel) (by omega) hi prime)

private def table3203443 : List Entry := [⟨2,2,4,10262047054241⟩,⟨3,11,3,10262047054159⟩,⟨11,10,6,10262047054141⟩,⟨27,6,8,10262047053827⟩,⟨2,7,7,10262047054069⟩,⟨3,15,2,10262047053641⟩,⟨11,24,5,10262047007867⟩,⟨27,3,11,10262047046353⟩]
private theorem at3203443 : Packed 3203443 :=
  packed_of_table table3203443 (by decide +kernel) ⟨p10262047054241,p10262047054159,p10262047054141,p10262047053827,p10262047054069,p10262047053641,p10262047007867,p10262047046353,True.intro⟩ (by decide +kernel)

theorem span3203443 {m : ℕ} (lo : 3203443 ≤ m) (hi : m < 3203461) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203443
  · simpa only [same] using at3203443
  · exact False.elim (no_prime_in_gap (start:=3203444) (ds:=[2,3,2,13,2,71,2,3,2,11,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
