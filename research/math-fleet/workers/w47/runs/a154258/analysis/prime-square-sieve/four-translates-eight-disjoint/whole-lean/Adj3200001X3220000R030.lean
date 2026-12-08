import AdjacentEightKernel
import Adj3200001X3220000P229
import Adj3200001X3220000P230

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204209 : List Entry := [⟨2,4,7,10266955315511⟩,⟨3,3,8,10266955315241⟩,⟨11,15,2,10266955315081⟩,⟨27,13,6,10266955315411⟩,⟨2,20,5,10266955308893⟩,⟨3,5,12,10266955294943⟩,⟨11,9,10,10266955312633⟩,⟨27,17,3,10266955314107⟩]
private theorem at3204209 : Packed 3204209 :=
  packed_of_table table3204209 (by decide +kernel) ⟨p10266955315511,p10266955315241,p10266955315081,p10266955315411,p10266955308893,p10266955294943,p10266955312633,p10266955314107,True.intro⟩ (by decide +kernel)

theorem span3204209 {m : ℕ} (lo : 3204209 ≤ m) (hi : m < 3204247) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204209
  · simpa only [same] using at3204209
  · exact False.elim (no_prime_in_gap (start:=3204210) (ds:=[2,17,2,3,2,5,2,19,2,3,2,53,2,11,2,3,2,13,2,7,2,3,2,311,2,5,2,3,2,29,2,677,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204247 : List Entry := [⟨2,20,13,10267198775957⟩,⟨3,10,6,10267198836893⟩,⟨11,16,3,10267198836029⟩,⟨27,9,5,10267198836977⟩,⟨2,26,2,10267198715617⟩,⟨3,3,7,10267198836841⟩,⟨11,15,8,10267198835969⟩,⟨27,12,4,10267198836883⟩]
private theorem at3204247 : Packed 3204247 :=
  packed_of_table table3204247 (by decide +kernel) ⟨p10267198775957,p10267198836893,p10267198836029,p10267198836977,p10267198715617,p10267198836841,p10267198835969,p10267198836883,True.intro⟩ (by decide +kernel)

theorem span3204247 {m : ℕ} (lo : 3204247 ≤ m) (hi : m < 3204251) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204247
  · simpa only [same] using at3204247
  · exact False.elim (no_prime_in_gap (start:=3204248) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204251 : List Entry := [⟨2,5,4,10267224470989⟩,⟨3,3,5,10267224470977⟩,⟨11,15,2,10267224470401⟩,⟨27,10,3,10267224470969⟩,⟨2,7,7,10267224470821⟩,⟨3,2,6,10267224470939⟩,⟨11,24,11,10267224416723⟩,⟨27,6,8,10267224470579⟩]
private theorem at3204251 : Packed 3204251 :=
  packed_of_table table3204251 (by decide +kernel) ⟨p10267224470989,p10267224470977,p10267224470401,p10267224470969,p10267224470821,p10267224470939,p10267224416723,p10267224470579,True.intro⟩ (by decide +kernel)

theorem span3204251 {m : ℕ} (lo : 3204251 ≤ m) (hi : m < 3204259) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204251
  · simpa only [same] using at3204251
  · exact False.elim (no_prime_in_gap (start:=3204252) (ds:=[2,13,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3204259 : List Entry := [⟨2,7,7,10267275738901⟩,⟨3,6,5,10267275739051⟩,⟨11,15,2,10267275738481⟩,⟨27,2,6,10267275739043⟩,⟨2,5,8,10267275738637⟩,⟨3,11,3,10267275738991⟩,⟨11,21,4,10267275728137⟩,⟨27,10,9,10267275737897⟩]
private theorem at3204259 : Packed 3204259 :=
  packed_of_table table3204259 (by decide +kernel) ⟨p10267275738901,p10267275739051,p10267275738481,p10267275739043,p10267275738637,p10267275738991,p10267275728137,p10267275737897,True.intro⟩ (by decide +kernel)

theorem span3204259 {m : ℕ} (lo : 3204259 ≤ m) (hi : m < 3204263) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204259
  · simpa only [same] using at3204259
  · exact False.elim (no_prime_in_gap (start:=3204260) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204263 : List Entry := [⟨2,5,4,10267301373157⟩,⟨3,9,5,10267301373113⟩,⟨11,7,3,10267301373163⟩,⟨27,15,7,10267301372417⟩,⟨2,2,8,10267301372729⟩,⟨3,10,6,10267301373053⟩,⟨11,4,9,10267301372021⟩,⟨27,3,10,10267301370169⟩]
private theorem at3204263 : Packed 3204263 :=
  packed_of_table table3204263 (by decide +kernel) ⟨p10267301373157,p10267301373113,p10267301373163,p10267301372417,p10267301372729,p10267301373053,p10267301372021,p10267301370169,True.intro⟩ (by decide +kernel)

theorem span3204263 {m : ℕ} (lo : 3204263 ≤ m) (hi : m < 3204281) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204263
  · simpa only [same] using at3204263
  · exact False.elim (no_prime_in_gap (start:=3204264) (ds:=[2,5,2,3,2,61,2,7,2,3,2,5,2,367,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204281 : List Entry := [⟨2,10,4,10267416726899⟩,⟨3,11,6,10267416726811⟩,⟨11,3,8,10267416726529⟩,⟨27,14,3,10267416726607⟩,⟨2,25,2,10267416651937⟩,⟨3,9,7,10267416726761⟩,⟨11,15,5,10267416726337⟩,⟨27,18,10,10267416721379⟩]
private theorem at3204281 : Packed 3204281 :=
  packed_of_table table3204281 (by decide +kernel) ⟨p10267416726899,p10267416726811,p10267416726529,p10267416726607,p10267416651937,p10267416726761,p10267416726337,p10267416721379,True.intro⟩ (by decide +kernel)

theorem span3204281 {m : ℕ} (lo : 3204281 ≤ m) (hi : m < 3204283) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204281
  · simpa only [same] using at3204281
  · exact False.elim (no_prime_in_gap (start:=3204282) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204283 : List Entry := [⟨2,10,13,10267429489747⟩,⟨3,11,3,10267429543999⟩,⟨11,12,10,10267429540931⟩,⟨27,6,7,10267429543939⟩,⟨2,28,11,10267429218359⟩,⟨3,18,5,10267429541483⟩,⟨11,23,6,10267429515379⟩,⟨27,21,4,10267429533161⟩]
private theorem at3204283 : Packed 3204283 :=
  packed_of_table table3204283 (by decide +kernel) ⟨p10267429489747,p10267429543999,p10267429540931,p10267429543939,p10267429218359,p10267429541483,p10267429515379,p10267429533161,True.intro⟩ (by decide +kernel)

theorem span3204283 {m : ℕ} (lo : 3204283 ≤ m) (hi : m < 3204307) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204283
  · simpa only [same] using at3204283
  · exact False.elim (no_prime_in_gap (start:=3204284) (ds:=[2,3,2,223,2,11,2,3,2,19,2,5,2,3,2,7,2,71,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204307 : List Entry := [⟨2,7,4,10267583350229⟩,⟨3,14,6,10267583349811⟩,⟨11,9,5,10267583350201⟩,⟨27,12,8,10267583349691⟩,⟨2,2,7,10267583350081⟩,⟨3,18,2,10267583347667⟩,⟨11,16,9,10267583348117⟩,⟨27,6,10,10267583347243⟩]
private theorem at3204307 : Packed 3204307 :=
  packed_of_table table3204307 (by decide +kernel) ⟨p10267583350229,p10267583349811,p10267583350201,p10267583349691,p10267583350081,p10267583347667,p10267583348117,p10267583347243,True.intro⟩ (by decide +kernel)

theorem span3204307 {m : ℕ} (lo : 3204307 ≤ m) (hi : m < 3204373) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204307
  · simpa only [same] using at3204307
  · exact False.elim (no_prime_in_gap (start:=3204308) (ds:=[2,3,2,11,2,7,2,3,2,43,2,47,2,3,2,857,2,5,2,3,2,107,2,13,2,3,2,5,2,23,2,3,2,7,2,541,2,3,2,17,2,59,2,3,2,607,2,5,2,3,2,641,2,1217,2,3,2,5,2,139,2,3,2,151,2]) (by decide +kernel) (by omega) hi prime)

private def table3204373 : List Entry := [⟨2,5,4,10268006323117⟩,⟨3,11,9,10268006321887⟩,⟨11,12,5,10268006322971⟩,⟨27,13,3,10268006322919⟩,⟨2,8,2,10268006323109⟩,⟨3,19,6,10268006318887⟩,⟨11,15,7,10268006322361⟩,⟨27,3,11,10268006315233⟩]
private theorem at3204373 : Packed 3204373 :=
  packed_of_table table3204373 (by decide +kernel) ⟨p10268006323117,p10268006321887,p10268006322971,p10268006322919,p10268006323109,p10268006318887,p10268006322361,p10268006315233,True.intro⟩ (by decide +kernel)

theorem span3204373 {m : ℕ} (lo : 3204373 ≤ m) (hi : m < 3204389) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204373
  · simpa only [same] using at3204373
  · exact False.elim (no_prime_in_gap (start:=3204374) (ds:=[2,3,2,11,2,193,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204389 : List Entry := [⟨2,7,7,10268108863141⟩,⟨3,21,11,10268108844457⟩,⟨11,9,5,10268108863273⟩,⟨27,14,3,10268108862967⟩,⟨2,5,8,10268108862877⟩,⟨3,22,12,10268108824877⟩,⟨11,8,6,10268108863247⟩,⟨27,15,10,10268108859713⟩]
private theorem at3204389 : Packed 3204389 :=
  packed_of_table table3204389 (by decide +kernel) ⟨p10268108863141,p10268108844457,p10268108863273,p10268108862967,p10268108862877,p10268108824877,p10268108863247,p10268108859713,True.intro⟩ (by decide +kernel)

theorem span3204389 {m : ℕ} (lo : 3204389 ≤ m) (hi : m < 3204401) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204389
  · simpa only [same] using at3204389
  · exact False.elim (no_prime_in_gap (start:=3204390) (ds:=[2,61,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
