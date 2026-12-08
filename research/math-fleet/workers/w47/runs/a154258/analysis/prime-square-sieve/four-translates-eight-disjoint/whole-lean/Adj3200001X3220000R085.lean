import AdjacentEightKernel
import Adj3200001X3220000P275

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212257 : List Entry := [⟨2,2,7,10318595033881⟩,⟨3,14,3,10318595033671⟩,⟨11,9,4,10318595034017⟩,⟨27,13,9,10318595032687⟩,⟨2,7,8,10318595033597⟩,⟨3,16,12,10318595012329⟩,⟨11,15,2,10318595033449⟩,⟨27,6,11,10318595026147⟩]
private theorem at3212257 : Packed 3212257 :=
  packed_of_table table3212257 (by decide +kernel) ⟨p10318595033881,p10318595033671,p10318595034017,p10318595032687,p10318595033597,p10318595012329,p10318595033449,p10318595026147,True.intro⟩ (by decide +kernel)

theorem span3212257 {m : ℕ} (lo : 3212257 ≤ m) (hi : m < 3212263) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212257
  · simpa only [same] using at3212257
  · exact False.elim (no_prime_in_gap (start:=3212258) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3212263 : List Entry := [⟨2,2,8,10318633580729⟩,⟨3,14,3,10318633580791⟩,⟨11,17,6,10318633579519⟩,⟨27,15,7,10318633580417⟩,⟨2,10,13,10318633526827⟩,⟨3,6,10,10318633578139⟩,⟨11,13,12,10318633560211⟩,⟨27,11,9,10318633579951⟩]
private theorem at3212263 : Packed 3212263 :=
  packed_of_table table3212263 (by decide +kernel) ⟨p10318633580729,p10318633580791,p10318633579519,p10318633580417,p10318633526827,p10318633578139,p10318633560211,p10318633579951,True.intro⟩ (by decide +kernel)

theorem span3212263 {m : ℕ} (lo : 3212263 ≤ m) (hi : m < 3212267) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212263
  · simpa only [same] using at3212263
  · exact False.elim (no_prime_in_gap (start:=3212264) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212267 : List Entry := [⟨2,11,4,10318659279193⟩,⟨3,15,5,10318659278657⟩,⟨11,9,10,10318659276241⟩,⟨27,7,6,10318659279239⟩,⟨2,16,11,10318659270383⟩,⟨3,17,3,10318659277691⟩,⟨11,2,12,10318659258563⟩,⟨27,12,8,10318659278731⟩]
private theorem at3212267 : Packed 3212267 :=
  packed_of_table table3212267 (by decide +kernel) ⟨p10318659279193,p10318659278657,p10318659276241,p10318659279239,p10318659270383,p10318659277691,p10318659258563,p10318659278731,True.intro⟩ (by decide +kernel)

theorem span3212267 {m : ℕ} (lo : 3212267 ≤ m) (hi : m < 3212317) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212267
  · simpa only [same] using at3212267
  · exact False.elim (no_prime_in_gap (start:=3212268) (ds:=[2,17,2,3,2,19,2,5,2,3,2,7,2,593,2,3,2,5,2,13,2,3,2,149,2,7,2,3,2,11,2,509,2,3,2,17,2,5,2,3,2,41,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212317 : List Entry := [⟨2,11,4,10318980508393⟩,⟨3,3,7,10318980508321⟩,⟨11,10,6,10318980508381⟩,⟨27,14,9,10318980506983⟩,⟨2,7,8,10318980508037⟩,⟨3,6,10,10318980505459⟩,⟨11,16,3,10318980507509⟩,⟨27,9,13,10318980454193⟩]
private theorem at3212317 : Packed 3212317 :=
  packed_of_table table3212317 (by decide +kernel) ⟨p10318980508393,p10318980508321,p10318980508381,p10318980506983,p10318980508037,p10318980505459,p10318980507509,p10318980454193,True.intro⟩ (by decide +kernel)

theorem span3212317 {m : ℕ} (lo : 3212317 ≤ m) (hi : m < 3212323) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212317
  · simpa only [same] using at3212317
  · exact False.elim (no_prime_in_gap (start:=3212318) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3212323 : List Entry := [⟨2,13,4,10319019056089⟩,⟨3,5,3,10319019056323⟩,⟨11,10,9,10319019055129⟩,⟨27,12,8,10319019055771⟩,⟨2,17,2,10319019054733⟩,⟨3,18,7,10319019053579⟩,⟨11,15,11,10319019047809⟩,⟨27,11,12,10319019035531⟩]
private theorem at3212323 : Packed 3212323 :=
  packed_of_table table3212323 (by decide +kernel) ⟨p10319019056089,p10319019056323,p10319019055129,p10319019055771,p10319019054733,p10319019053579,p10319019047809,p10319019035531,True.intro⟩ (by decide +kernel)

theorem span3212323 {m : ℕ} (lo : 3212323 ≤ m) (hi : m < 3212329) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212323
  · simpa only [same] using at3212323
  · exact False.elim (no_prime_in_gap (start:=3212324) (ds:=[2,3,2,1093,2]) (by decide +kernel) (by omega) hi prime)

private def table3212329 : List Entry := [⟨2,2,7,10319057604073⟩,⟨3,10,9,10319057603033⟩,⟨11,15,2,10319057603641⟩,⟨27,9,5,10319057604209⟩,⟨2,13,4,10319057604001⟩,⟨3,17,3,10319057602643⟩,⟨11,14,12,10319057583139⟩,⟨27,6,8,10319057603819⟩]
private theorem at3212329 : Packed 3212329 :=
  packed_of_table table3212329 (by decide +kernel) ⟨p10319057604073,p10319057603033,p10319057603641,p10319057604209,p10319057604001,p10319057602643,p10319057583139,p10319057603819,True.intro⟩ (by decide +kernel)

theorem span3212329 {m : ℕ} (lo : 3212329 ≤ m) (hi : m < 3212347) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212329
  · simpa only [same] using at3212329
  · exact False.elim (no_prime_in_gap (start:=3212330) (ds:=[2,3,2,283,2,5,2,3,2,13,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212347 : List Entry := [⟨2,10,4,10319173248347⟩,⟨3,6,5,10319173248379⟩,⟨11,16,3,10319173247429⟩,⟨27,11,6,10319173248283⟩,⟨2,13,8,10319173247737⟩,⟨3,18,10,10319173242803⟩,⟨11,20,9,10319173240499⟩,⟨27,3,11,10319173240513⟩]
private theorem at3212347 : Packed 3212347 :=
  packed_of_table table3212347 (by decide +kernel) ⟨p10319173248347,p10319173248379,p10319173247429,p10319173248283,p10319173247737,p10319173242803,p10319173240499,p10319173240513,True.intro⟩ (by decide +kernel)

theorem span3212347 {m : ℕ} (lo : 3212347 ≤ m) (hi : m < 3212353) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212347
  · simpa only [same] using at3212347
  · exact False.elim (no_prime_in_gap (start:=3212348) (ds:=[2,3,2,367,2]) (by decide +kernel) (by omega) hi prime)

private def table3212353 : List Entry := [⟨2,17,5,10319211794989⟩,⟨3,19,3,10319211792427⟩,⟨11,9,7,10319211796417⟩,⟨27,2,6,10319211796571⟩,⟨2,7,10,10319211793573⟩,⟨3,5,12,10319211775871⟩,⟨11,6,8,10319211796171⟩,⟨27,12,4,10319211796483⟩]
private theorem at3212353 : Packed 3212353 :=
  packed_of_table table3212353 (by decide +kernel) ⟨p10319211794989,p10319211792427,p10319211796417,p10319211796571,p10319211793573,p10319211775871,p10319211796171,p10319211796483,True.intro⟩ (by decide +kernel)

theorem span3212353 {m : ℕ} (lo : 3212353 ≤ m) (hi : m < 3212381) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212353
  · simpa only [same] using at3212353
  · exact False.elim (no_prime_in_gap (start:=3212354) (ds:=[2,3,2,1499,2,29,2,3,2,7,2,5,2,3,2,277,2,17,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212381 : List Entry := [⟨2,2,5,10319391689137⟩,⟨3,10,9,10319391687953⟩,⟨11,16,3,10319391688181⟩,⟨27,7,6,10319391689111⟩,⟨2,5,8,10319391688717⟩,⟨3,9,13,10319391634841⟩,⟨11,18,2,10319391686587⟩,⟨27,22,12,10319391650741⟩]
private theorem at3212381 : Packed 3212381 :=
  packed_of_table table3212381 (by decide +kernel) ⟨p10319391689137,p10319391687953,p10319391688181,p10319391689111,p10319391688717,p10319391634841,p10319391686587,p10319391650741,True.intro⟩ (by decide +kernel)

theorem span3212381 {m : ℕ} (lo : 3212381 ≤ m) (hi : m < 3212389) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212381
  · simpa only [same] using at3212381
  · exact False.elim (no_prime_in_gap (start:=3212382) (ds:=[2,53,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3212389 : List Entry := [⟨2,2,5,10319443087297⟩,⟨3,11,3,10319443087231⟩,⟨11,3,8,10319443086889⟩,⟨27,5,9,10319443086187⟩,⟨2,10,2,10319443087267⟩,⟨3,6,7,10319443087147⟩,⟨11,15,4,10319443086713⟩,⟨27,17,6,10319443085687⟩]
private theorem at3212389 : Packed 3212389 :=
  packed_of_table table3212389 (by decide +kernel) ⟨p10319443087297,p10319443087231,p10319443086889,p10319443086187,p10319443087267,p10319443087147,p10319443086713,p10319443085687,True.intro⟩ (by decide +kernel)

theorem span3212389 {m : ℕ} (lo : 3212389 ≤ m) (hi : m < 3212413) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212389
  · simpa only [same] using at3212389
  · exact False.elim (no_prime_in_gap (start:=3212390) (ds:=[2,3,2,1607,2,5,2,3,2,239,2,43,2,3,2,5,2,11,2,3,2,401,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
