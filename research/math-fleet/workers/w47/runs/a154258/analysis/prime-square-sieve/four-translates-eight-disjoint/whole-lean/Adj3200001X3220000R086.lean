import AdjacentEightKernel
import Adj3200001X3220000P275
import Adj3200001X3220000P276

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212413 : List Entry := [⟨2,10,7,10319597282347⟩,⟨3,11,9,10319597281327⟩,⟨11,17,6,10319597280919⟩,⟨27,6,14,10319597140459⟩,⟨2,13,4,10319597282329⟩,⟨3,21,5,10319597271601⟩,⟨11,9,10,10319597279521⟩,⟨27,27,2,10319597086177⟩]
private theorem at3212413 : Packed 3212413 :=
  packed_of_table table3212413 (by decide +kernel) ⟨p10319597282347,p10319597281327,p10319597280919,p10319597140459,p10319597282329,p10319597271601,p10319597279521,p10319597086177,True.intro⟩ (by decide +kernel)

theorem span3212413 {m : ℕ} (lo : 3212413 ≤ m) (hi : m < 3212423) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212413
  · simpa only [same] using at3212413
  · exact False.elim (no_prime_in_gap (start:=3212414) (ds:=[2,3,2,13,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212423 : List Entry := [⟨2,5,4,10319661530917⟩,⟨3,9,5,10319661530873⟩,⟨11,12,7,10319661530627⟩,⟨27,10,3,10319661530897⟩,⟨2,8,2,10319661530909⟩,⟨3,6,10,10319661527899⟩,⟨11,2,9,10319661529783⟩,⟨27,7,6,10319661530879⟩]
private theorem at3212423 : Packed 3212423 :=
  packed_of_table table3212423 (by decide +kernel) ⟨p10319661530917,p10319661530873,p10319661530627,p10319661530897,p10319661530909,p10319661527899,p10319661529783,p10319661530879,True.intro⟩ (by decide +kernel)

theorem span3212423 {m : ℕ} (lo : 3212423 ≤ m) (hi : m < 3212431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212423
  · simpa only [same] using at3212423
  · exact False.elim (no_prime_in_gap (start:=3212424) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3212431 : List Entry := [⟨2,2,4,10319712929753⟩,⟨3,3,8,10319712929321⟩,⟨11,16,3,10319712928781⟩,⟨27,5,9,10319712928627⟩,⟨2,7,2,10319712929749⟩,⟨3,21,5,10319712918793⟩,⟨11,17,6,10319712928111⟩,⟨27,9,10,10319712926729⟩]
private theorem at3212431 : Packed 3212431 :=
  packed_of_table table3212431 (by decide +kernel) ⟨p10319712929753,p10319712929321,p10319712928781,p10319712928627,p10319712929749,p10319712918793,p10319712928111,p10319712926729,True.intro⟩ (by decide +kernel)

theorem span3212431 {m : ℕ} (lo : 3212431 ≤ m) (hi : m < 3212453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212431
  · simpa only [same] using at3212431
  · exact False.elim (no_prime_in_gap (start:=3212432) (ds:=[2,3,2,5,2,31,2,3,2,1151,2,13,2,3,2,7,2,67,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212453 : List Entry := [⟨2,5,4,10319854277197⟩,⟨3,10,6,10319854277093⟩,⟨11,12,13,10319854222787⟩,⟨27,2,9,10319854276079⟩,⟨2,7,8,10319854276757⟩,⟨3,3,7,10319854277041⟩,⟨11,25,3,10319854202191⟩,⟨27,6,10,10319854274203⟩]
private theorem at3212453 : Packed 3212453 :=
  packed_of_table table3212453 (by decide +kernel) ⟨p10319854277197,p10319854277093,p10319854222787,p10319854276079,p10319854276757,p10319854277041,p10319854202191,p10319854274203,True.intro⟩ (by decide +kernel)

theorem span3212453 {m : ℕ} (lo : 3212453 ≤ m) (hi : m < 3212471) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212453
  · simpa only [same] using at3212453
  · exact False.elim (no_prime_in_gap (start:=3212454) (ds:=[2,5,2,3,2,691,2,7,2,3,2,5,2,103,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212471 : List Entry := [⟨2,2,4,10319969925833⟩,⟨3,3,5,10319969925817⟩,⟨11,12,7,10319969925539⟩,⟨27,10,3,10319969925809⟩,⟨2,7,2,10319969925829⟩,⟨3,5,9,10319969924683⟩,⟨11,15,8,10319969924801⟩,⟨27,19,6,10319969921623⟩]
private theorem at3212471 : Packed 3212471 :=
  packed_of_table table3212471 (by decide +kernel) ⟨p10319969925833,p10319969925817,p10319969925539,p10319969925809,p10319969925829,p10319969924683,p10319969924801,p10319969921623,True.intro⟩ (by decide +kernel)

theorem span3212471 {m : ℕ} (lo : 3212471 ≤ m) (hi : m < 3212483) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212471
  · simpa only [same] using at3212471
  · exact False.elim (no_prime_in_gap (start:=3212472) (ds:=[2,11,2,3,2,113,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212483 : List Entry := [⟨2,4,2,10320047025287⟩,⟨3,11,3,10320047025199⟩,⟨11,19,12,10320047000383⟩,⟨27,3,8,10320047024873⟩,⟨2,16,5,10320047024279⟩,⟨3,13,9,10320047023903⟩,⟨11,24,7,10320046978763⟩,⟨27,15,10,10320047021681⟩]
private theorem at3212483 : Packed 3212483 :=
  packed_of_table table3212483 (by decide +kernel) ⟨p10320047025287,p10320047025199,p10320047000383,p10320047024873,p10320047024279,p10320047023903,p10320046978763,p10320047021681,True.intro⟩ (by decide +kernel)

theorem span3212483 {m : ℕ} (lo : 3212483 ≤ m) (hi : m < 3212509) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212483
  · simpa only [same] using at3212483
  · exact False.elim (no_prime_in_gap (start:=3212484) (ds:=[2,5,2,3,2,7,2,59,2,3,2,5,2,47,2,3,2,19,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3212509 : List Entry := [⟨2,4,2,10320214075079⟩,⟨3,2,6,10320214075019⟩,⟨11,9,7,10320214074889⟩,⟨27,18,5,10320214072499⟩,⟨2,10,8,10320214074587⟩,⟨3,11,3,10320214074991⟩,⟨11,17,9,10320214072339⟩,⟨27,6,13,10320214020811⟩]
private theorem at3212509 : Packed 3212509 :=
  packed_of_table table3212509 (by decide +kernel) ⟨p10320214075079,p10320214075019,p10320214074889,p10320214072499,p10320214074587,p10320214074991,p10320214072339,p10320214020811,True.intro⟩ (by decide +kernel)

theorem span3212509 {m : ℕ} (lo : 3212509 ≤ m) (hi : m < 3212519) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212509
  · simpa only [same] using at3212509
  · exact False.elim (no_prime_in_gap (start:=3212510) (ds:=[2,3,2,131,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212519 : List Entry := [⟨2,10,2,10320278325307⟩,⟨3,15,5,10320278324729⟩,⟨11,20,6,10320278318543⟩,⟨27,21,7,10320278314273⟩,⟨2,13,4,10320278325121⟩,⟨3,6,10,10320278322331⟩,⟨11,11,12,10320278304547⟩,⟨27,27,13,10320278074681⟩]
private theorem at3212519 : Packed 3212519 :=
  packed_of_table table3212519 (by decide +kernel) ⟨p10320278325307,p10320278324729,p10320278318543,p10320278314273,p10320278325121,p10320278322331,p10320278304547,p10320278074681,True.intro⟩ (by decide +kernel)

theorem span3212519 {m : ℕ} (lo : 3212519 ≤ m) (hi : m < 3212527) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212519
  · simpa only [same] using at3212519
  · exact False.elim (no_prime_in_gap (start:=3212520) (ds:=[2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212527 : List Entry := [⟨2,7,4,10320329725709⟩,⟨3,11,6,10320329725579⟩,⟨11,12,5,10320329725571⟩,⟨27,9,7,10320329725553⟩,⟨2,2,11,10320329717809⟩,⟨3,3,8,10320329725289⟩,⟨11,8,9,10320329724563⟩,⟨27,18,10,10320329720147⟩]
private theorem at3212527 : Packed 3212527 :=
  packed_of_table table3212527 (by decide +kernel) ⟨p10320329725709,p10320329725579,p10320329725571,p10320329725553,p10320329717809,p10320329725289,p10320329724563,p10320329720147,True.intro⟩ (by decide +kernel)

theorem span3212527 {m : ℕ} (lo : 3212527 ≤ m) (hi : m < 3212551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212527
  · simpa only [same] using at3212527
  · exact False.elim (no_prime_in_gap (start:=3212528) (ds:=[2,3,2,7,2,29,2,3,2,71,2,11,2,3,2,97,2,5,2,3,2,251,2]) (by decide +kernel) (by omega) hi prime)

private def table3212551 : List Entry := [⟨2,8,11,10320483919661⟩,⟨3,6,4,10320483927587⟩,⟨11,10,6,10320483927493⟩,⟨27,18,10,10320483922019⟩,⟨2,4,13,10320483873311⟩,⟨3,13,3,10320483927367⟩,⟨11,16,9,10320483925469⟩,⟨27,21,8,10320483916241⟩]
private theorem at3212551 : Packed 3212551 :=
  packed_of_table table3212551 (by decide +kernel) ⟨p10320483919661,p10320483927587,p10320483927493,p10320483922019,p10320483873311,p10320483927367,p10320483925469,p10320483916241,True.intro⟩ (by decide +kernel)

theorem span3212551 {m : ℕ} (lo : 3212551 ≤ m) (hi : m < 3212581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212551
  · simpa only [same] using at3212551
  · exact False.elim (no_prime_in_gap (start:=3212552) (ds:=[2,3,2,5,2,109,2,3,2,11,2,953,2,3,2,163,2,181,2,3,2,7,2,5,2,3,2,167,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
