import AdjacentEightKernel
import Adj3200001X3220000P280

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3213269 : List Entry := [⟨2,10,7,10325097666139⟩,⟨3,6,4,10325097666347⟩,⟨11,8,6,10325097666287⟩,⟨27,14,3,10325097666007⟩,⟨2,22,8,10325097648211⟩,⟨3,19,9,10325097661027⟩,⟨11,9,10,10325097663313⟩,⟨27,15,2,10325097665777⟩]
private theorem at3213269 : Packed 3213269 :=
  packed_of_table table3213269 (by decide +kernel) ⟨p10325097666139,p10325097666347,p10325097666287,p10325097666007,p10325097648211,p10325097661027,p10325097663313,p10325097665777,True.intro⟩ (by decide +kernel)

theorem span3213269 {m : ℕ} (lo : 3213269 ≤ m) (hi : m < 3213277) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213269
  · simpa only [same] using at3213269
  · exact False.elim (no_prime_in_gap (start:=3213270) (ds:=[2,257,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3213277 : List Entry := [⟨2,7,4,10325149078709⟩,⟨3,5,3,10325149078723⟩,⟨11,6,8,10325149078291⟩,⟨27,9,7,10325149078553⟩,⟨2,16,10,10325149074719⟩,⟨3,10,6,10325149078613⟩,⟨11,18,5,10325149076131⟩,⟨27,13,9,10325149077367⟩]
private theorem at3213277 : Packed 3213277 :=
  packed_of_table table3213277 (by decide +kernel) ⟨p10325149078709,p10325149078723,p10325149078291,p10325149078553,p10325149074719,p10325149078613,p10325149076131,p10325149077367,True.intro⟩ (by decide +kernel)

theorem span3213277 {m : ℕ} (lo : 3213277 ≤ m) (hi : m < 3213281) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213277
  · simpa only [same] using at3213277
  · exact False.elim (no_prime_in_gap (start:=3213278) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213281 : List Entry := [⟨2,2,5,10325174784937⟩,⟨3,11,3,10325174784871⟩,⟨11,18,4,10325174782379⟩,⟨27,6,7,10325174784811⟩,⟨2,10,2,10325174784907⟩,⟨3,14,9,10325174783431⟩,⟨11,20,6,10325174778143⟩,⟨27,21,8,10325174773601⟩]
private theorem at3213281 : Packed 3213281 :=
  packed_of_table table3213281 (by decide +kernel) ⟨p10325174784937,p10325174784871,p10325174782379,p10325174784811,p10325174784907,p10325174783431,p10325174778143,p10325174773601,True.intro⟩ (by decide +kernel)

theorem span3213281 {m : ℕ} (lo : 3213281 ≤ m) (hi : m < 3213283) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213281
  · simpa only [same] using at3213281
  · exact False.elim (no_prime_in_gap (start:=3213282) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3213283 : List Entry := [⟨2,7,4,10325187638069⟩,⟨3,15,7,10325187637313⟩,⟨11,16,6,10325187637049⟩,⟨27,3,8,10325187637673⟩,⟨2,17,2,10325187636493⟩,⟨3,9,10,10325187635033⟩,⟨11,20,3,10325187631331⟩,⟨27,18,5,10325187635507⟩]
private theorem at3213283 : Packed 3213283 :=
  packed_of_table table3213283 (by decide +kernel) ⟨p10325187638069,p10325187637313,p10325187637049,p10325187637673,p10325187636493,p10325187635033,p10325187631331,p10325187635507,True.intro⟩ (by decide +kernel)

theorem span3213283 {m : ℕ} (lo : 3213283 ≤ m) (hi : m < 3213349) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213283
  · simpa only [same] using at3213283
  · exact False.elim (no_prime_in_gap (start:=3213284) (ds:=[2,3,2,7,2,17,2,3,2,41,2,5,2,3,2,19,2,7,2,3,2,5,2,23,2,3,2,419,2,577,2,3,2,59,2,97,2,3,2,17,2,5,2,3,2,7,2,11,2,3,2,5,2,19,2,3,2,967,2,7,2,3,2,43,2]) (by decide +kernel) (by omega) hi prime)

private def table3213349 : List Entry := [⟨2,8,7,10325611795613⟩,⟨3,11,6,10325611795651⟩,⟨11,12,5,10325611795643⟩,⟨27,17,3,10325611794227⟩,⟨2,10,10,10325611792723⟩,⟨3,3,8,10325611795361⟩,⟨11,23,9,10325611765999⟩,⟨27,13,12,10325611774859⟩]
private theorem at3213349 : Packed 3213349 :=
  packed_of_table table3213349 (by decide +kernel) ⟨p10325611795613,p10325611795651,p10325611795643,p10325611794227,p10325611792723,p10325611795361,p10325611765999,p10325611774859,True.intro⟩ (by decide +kernel)

theorem span3213349 {m : ℕ} (lo : 3213349 ≤ m) (hi : m < 3213373) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213349
  · simpa only [same] using at3213349
  · exact False.elim (no_prime_in_gap (start:=3213350) (ds:=[2,3,2,11,2,5,2,3,2,353,2,773,2,3,2,5,2,31,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3213373 : List Entry := [⟨2,7,4,10325766037109⟩,⟨3,15,5,10325766036497⟩,⟨11,3,8,10325766036697⟩,⟨27,11,6,10325766037003⟩,⟨2,16,2,10325766036143⟩,⟨3,18,10,10325766031523⟩,⟨11,10,9,10325766035929⟩,⟨27,13,3,10325766036919⟩]
private theorem at3213373 : Packed 3213373 :=
  packed_of_table table3213373 (by decide +kernel) ⟨p10325766037109,p10325766036497,p10325766036697,p10325766037003,p10325766036143,p10325766031523,p10325766035929,p10325766036919,True.intro⟩ (by decide +kernel)

theorem span3213373 {m : ℕ} (lo : 3213373 ≤ m) (hi : m < 3213377) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213373
  · simpa only [same] using at3213373
  · exact False.elim (no_prime_in_gap (start:=3213374) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213377 : List Entry := [⟨2,7,8,10325791743677⟩,⟨3,10,9,10325791742921⟩,⟨11,15,2,10325791743529⟩,⟨27,19,6,10325791739911⟩,⟨2,4,10,10325791741103⟩,⟨3,18,7,10325791741379⟩,⟨11,23,3,10325791715479⟩,⟨27,3,11,10325791736233⟩]
private theorem at3213377 : Packed 3213377 :=
  packed_of_table table3213377 (by decide +kernel) ⟨p10325791743677,p10325791742921,p10325791743529,p10325791739911,p10325791741103,p10325791741379,p10325791715479,p10325791736233,True.intro⟩ (by decide +kernel)

theorem span3213377 {m : ℕ} (lo : 3213377 ≤ m) (hi : m < 3213383) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213377
  · simpa only [same] using at3213377
  · exact False.elim (no_prime_in_gap (start:=3213378) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213383 : List Entry := [⟨2,10,4,10325830304627⟩,⟨3,11,3,10325830304599⟩,⟨11,7,6,10325830304623⟩,⟨27,18,2,10325830302131⟩,⟨2,16,10,10325830300679⟩,⟨3,6,11,10325830296763⟩,⟨11,24,5,10325830258307⟩,⟨27,8,12,10325830283959⟩]
private theorem at3213383 : Packed 3213383 :=
  packed_of_table table3213383 (by decide +kernel) ⟨p10325830304627,p10325830304599,p10325830304623,p10325830302131,p10325830300679,p10325830296763,p10325830258307,p10325830283959,True.intro⟩ (by decide +kernel)

theorem span3213383 {m : ℕ} (lo : 3213383 ≤ m) (hi : m < 3213401) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213383
  · simpa only [same] using at3213383
  · exact False.elim (no_prime_in_gap (start:=3213384) (ds:=[2,5,2,3,2,71,2,17,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213401 : List Entry := [⟨2,10,7,10325945986579⟩,⟨3,11,3,10325945986711⟩,⟨11,4,9,10325945985653⟩,⟨27,14,6,10325945986387⟩,⟨2,13,4,10325945986561⟩,⟨3,15,11,10325945978273⟩,⟨11,18,2,10325945984227⟩,⟨27,6,14,10325945844691⟩]
private theorem at3213401 : Packed 3213401 :=
  packed_of_table table3213401 (by decide +kernel) ⟨p10325945986579,p10325945986711,p10325945985653,p10325945986387,p10325945986561,p10325945978273,p10325945984227,p10325945844691,True.intro⟩ (by decide +kernel)

theorem span3213401 {m : ℕ} (lo : 3213401 ≤ m) (hi : m < 3213421) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213401
  · simpa only [same] using at3213401
  · exact False.elim (no_prime_in_gap (start:=3213402) (ds:=[2,29,2,3,2,1487,2,359,2,3,2,7,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3213421 : List Entry := [⟨2,7,4,10326074523221⟩,⟨3,11,3,10326074523151⟩,⟨11,9,7,10326074523049⟩,⟨27,2,6,10326074523203⟩,⟨2,8,10,10326074520197⟩,⟨3,21,11,10326074504377⟩,⟨11,15,2,10326074522641⟩,⟨27,13,9,10326074521879⟩]
private theorem at3213421 : Packed 3213421 :=
  packed_of_table table3213421 (by decide +kernel) ⟨p10326074523221,p10326074523151,p10326074523049,p10326074523203,p10326074520197,p10326074504377,p10326074522641,p10326074521879,True.intro⟩ (by decide +kernel)

theorem span3213421 {m : ℕ} (lo : 3213421 ≤ m) (hi : m < 3213439) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213421
  · simpa only [same] using at3213421
  · exact False.elim (no_prime_in_gap (start:=3213422) (ds:=[2,3,2,5,2,7,2,3,2,13,2,43,2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
