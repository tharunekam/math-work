import AdjacentEightKernel
import Adj3200001X3220000P291
import Adj3200001X3220000P292

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215341 : List Entry := [⟨2,4,13,10338417691991⟩,⟨3,9,2,10338417746249⟩,⟨11,12,10,10338417743123⟩,⟨27,11,9,10338417745063⟩,⟨2,28,5,10338417428447⟩,⟨3,13,3,10338417746047⟩,⟨11,5,12,10338417725551⟩,⟨27,21,4,10338417735353⟩]
private theorem at3215341 : Packed 3215341 :=
  packed_of_table table3215341 (by decide +kernel) ⟨p10338417691991,p10338417746249,p10338417743123,p10338417745063,p10338417428447,p10338417746047,p10338417725551,p10338417735353,True.intro⟩ (by decide +kernel)

theorem span3215341 {m : ℕ} (lo : 3215341 ≤ m) (hi : m < 3215347) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215341
  · simpa only [same] using at3215341
  · exact False.elim (no_prime_in_gap (start:=3215342) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215347 : List Entry := [⟨2,4,7,10338456330239⟩,⟨3,15,2,10338456329801⟩,⟨11,2,9,10338456329263⟩,⟨27,7,6,10338456330359⟩,⟨2,8,13,10338456276101⟩,⟨3,25,3,10338456255383⟩,⟨11,13,12,10338456309451⟩,⟨27,6,8,10338456329987⟩]
private theorem at3215347 : Packed 3215347 :=
  packed_of_table table3215347 (by decide +kernel) ⟨p10338456330239,p10338456329801,p10338456329263,p10338456330359,p10338456276101,p10338456255383,p10338456309451,p10338456329987,True.intro⟩ (by decide +kernel)

theorem span3215347 {m : ℕ} (lo : 3215347 ≤ m) (hi : m < 3215369) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215347
  · simpa only [same] using at3215347
  · exact False.elim (no_prime_in_gap (start:=3215348) (ds:=[2,3,2,19,2,509,2,3,2,269,2,7,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215369 : List Entry := [⟨2,7,7,10338597805981⟩,⟨3,14,9,10338597804631⟩,⟨11,15,5,10338597805537⟩,⟨27,18,2,10338597803603⟩,⟨2,10,8,10338597805667⟩,⟨3,3,10,10338597803137⟩,⟨11,20,3,10338597799403⟩,⟨27,9,11,10338597798233⟩]
private theorem at3215369 : Packed 3215369 :=
  packed_of_table table3215369 (by decide +kernel) ⟨p10338597805981,p10338597804631,p10338597805537,p10338597803603,p10338597805667,p10338597803137,p10338597799403,p10338597798233,True.intro⟩ (by decide +kernel)

theorem span3215369 {m : ℕ} (lo : 3215369 ≤ m) (hi : m < 3215383) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215369
  · simpa only [same] using at3215369
  · exact False.elim (no_prime_in_gap (start:=3215370) (ds:=[2,61,2,3,2,5,2,11,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3215383 : List Entry := [⟨2,20,5,10338687829901⟩,⟨3,10,6,10338687836573⟩,⟨11,21,8,10338687825313⟩,⟨27,13,3,10338687836479⟩,⟨2,28,13,10338687464591⟩,⟨3,15,10,10338687833057⟩,⟨11,5,12,10338687815959⟩,⟨27,19,9,10338687831379⟩]
private theorem at3215383 : Packed 3215383 :=
  packed_of_table table3215383 (by decide +kernel) ⟨p10338687829901,p10338687836573,p10338687825313,p10338687836479,p10338687464591,p10338687833057,p10338687815959,p10338687831379,True.intro⟩ (by decide +kernel)

theorem span3215383 {m : ℕ} (lo : 3215383 ≤ m) (hi : m < 3215417) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215383
  · simpa only [same] using at3215383
  · exact False.elim (no_prime_in_gap (start:=3215384) (ds:=[2,3,2,7,2,19,2,3,2,983,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,37,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215417 : List Entry := [⟨2,2,4,10338906483881⟩,⟨3,5,3,10338906483883⟩,⟨11,10,6,10338906483781⟩,⟨27,21,7,10338906472801⟩,⟨2,8,2,10338906483869⟩,⟨3,3,8,10338906483449⟩,⟨11,23,9,10338906454087⟩,⟨27,13,12,10338906462947⟩]
private theorem at3215417 : Packed 3215417 :=
  packed_of_table table3215417 (by decide +kernel) ⟨p10338906483881,p10338906483883,p10338906483781,p10338906472801,p10338906483869,p10338906483449,p10338906454087,p10338906462947,True.intro⟩ (by decide +kernel)

theorem span3215417 {m : ℕ} (lo : 3215417 ≤ m) (hi : m < 3215447) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215417
  · simpa only [same] using at3215417
  · exact False.elim (no_prime_in_gap (start:=3215418) (ds:=[2,569,2,3,2,23,2,5,2,3,2,7,2,17,2,3,2,5,2,223,2,3,2,59,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215447 : List Entry := [⟨2,5,4,10339099409797⟩,⟨3,9,2,10339099409777⟩,⟨11,10,3,10339099409761⟩,⟨27,15,7,10339099409057⟩,⟨2,17,5,10339099408189⟩,⟨3,3,8,10339099409369⟩,⟨11,4,6,10339099409753⟩,⟨27,6,10,10339099406803⟩]
private theorem at3215447 : Packed 3215447 :=
  packed_of_table table3215447 (by decide +kernel) ⟨p10339099409797,p10339099409777,p10339099409761,p10339099409057,p10339099408189,p10339099409369,p10339099409753,p10339099406803,True.intro⟩ (by decide +kernel)

theorem span3215447 {m : ℕ} (lo : 3215447 ≤ m) (hi : m < 3215467) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215447
  · simpa only [same] using at3215447
  · exact False.elim (no_prime_in_gap (start:=3215448) (ds:=[2,313,2,3,2,97,2,5,2,3,2,13,2,823,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215467 : List Entry := [⟨2,7,4,10339228028069⟩,⟨3,9,2,10339228028057⟩,⟨11,4,6,10339228028033⟩,⟨27,6,7,10339228027939⟩,⟨2,10,5,10339228028011⟩,⟨3,13,9,10339228026703⟩,⟨11,18,10,10339228022491⟩,⟨27,19,3,10339228023931⟩]
private theorem at3215467 : Packed 3215467 :=
  packed_of_table table3215467 (by decide +kernel) ⟨p10339228028069,p10339228028057,p10339228028033,p10339228027939,p10339228028011,p10339228026703,p10339228022491,p10339228023931,True.intro⟩ (by decide +kernel)

theorem span3215467 {m : ℕ} (lo : 3215467 ≤ m) (hi : m < 3215473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215467
  · simpa only [same] using at3215467
  · exact False.elim (no_prime_in_gap (start:=3215468) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3215473 : List Entry := [⟨2,7,11,10339266605797⟩,⟨3,15,5,10339266613097⟩,⟨11,23,3,10339266585079⟩,⟨27,12,4,10339266613603⟩,⟨2,26,7,10339266492169⟩,⟨3,13,9,10339266612343⟩,⟨11,24,13,10339266513083⟩,⟨27,22,6,10339266595981⟩]
private theorem at3215473 : Packed 3215473 :=
  packed_of_table table3215473 (by decide +kernel) ⟨p10339266605797,p10339266613097,p10339266585079,p10339266613603,p10339266492169,p10339266612343,p10339266513083,p10339266595981,True.intro⟩ (by decide +kernel)

theorem span3215473 {m : ℕ} (lo : 3215473 ≤ m) (hi : m < 3215479) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215473
  · simpa only [same] using at3215473
  · exact False.elim (no_prime_in_gap (start:=3215474) (ds:=[2,3,2,353,2]) (by decide +kernel) (by omega) hi prime)

private def table3215479 : List Entry := [⟨2,4,7,10339305199271⟩,⟨3,2,3,10339305199439⟩,⟨11,9,5,10339305199393⟩,⟨27,5,9,10339305198307⟩,⟨2,14,4,10339305199057⟩,⟨3,11,6,10339305199291⟩,⟨11,3,8,10339305199009⟩,⟨27,21,2,10339305188521⟩]
private theorem at3215479 : Packed 3215479 :=
  packed_of_table table3215479 (by decide +kernel) ⟨p10339305199271,p10339305199439,p10339305199393,p10339305198307,p10339305199057,p10339305199291,p10339305199009,p10339305188521,True.intro⟩ (by decide +kernel)

theorem span3215479 {m : ℕ} (lo : 3215479 ≤ m) (hi : m < 3215539) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215479
  · simpa only [same] using at3215479
  · exact False.elim (no_prime_in_gap (start:=3215480) (ds:=[2,3,2,281,2,5,2,3,2,1453,2,29,2,3,2,5,2,43,2,3,2,163,2,19,2,3,2,41,2,11,2,3,2,7,2,5,2,3,2,71,2,727,2,3,2,5,2,7,2,3,2,11,2,17,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3215539 : List Entry := [⟨2,5,4,10339691060509⟩,⟨3,7,3,10339691060507⟩,⟨11,9,7,10339691060329⟩,⟨27,14,6,10339691060107⟩,⟨2,2,8,10339691060081⟩,⟨3,15,2,10339691059913⟩,⟨11,17,9,10339691057779⟩,⟨27,6,11,10339691052619⟩]
private theorem at3215539 : Packed 3215539 :=
  packed_of_table table3215539 (by decide +kernel) ⟨p10339691060509,p10339691060507,p10339691060329,p10339691060107,p10339691060081,p10339691059913,p10339691057779,p10339691052619,True.intro⟩ (by decide +kernel)

theorem span3215539 {m : ℕ} (lo : 3215539 ≤ m) (hi : m < 3215543) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215539
  · simpa only [same] using at3215539
  · exact False.elim (no_prime_in_gap (start:=3215540) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
