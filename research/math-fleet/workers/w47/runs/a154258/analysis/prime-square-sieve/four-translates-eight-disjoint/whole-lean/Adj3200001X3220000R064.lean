import AdjacentEightKernel
import Adj3200001X3220000P257
import Adj3200001X3220000P258

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209267 : List Entry := [⟨2,4,5,10299394677263⟩,⟨3,2,6,10299394677227⟩,⟨11,10,3,10299394677241⟩,⟨27,3,8,10299394676873⟩,⟨2,17,10,10299394672669⟩,⟨3,6,11,10299394669363⟩,⟨11,9,7,10299394677097⟩,⟨27,7,9,10299394676147⟩]
private theorem at3209267 : Packed 3209267 :=
  packed_of_table table3209267 (by decide +kernel) ⟨p10299394677263,p10299394677227,p10299394677241,p10299394676873,p10299394672669,p10299394669363,p10299394677097,p10299394676147,True.intro⟩ (by decide +kernel)

theorem span3209267 {m : ℕ} (lo : 3209267 ≤ m) (hi : m < 3209279) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209267
  · simpa only [same] using at3209267
  · exact False.elim (no_prime_in_gap (start:=3209268) (ds:=[2,7,2,3,2,199,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209279 : List Entry := [⟨2,10,7,10299471699619⟩,⟨3,3,5,10299471699817⟩,⟨11,15,4,10299471699233⟩,⟨27,13,6,10299471699571⟩,⟨2,4,11,10299471691919⟩,⟨3,18,2,10299471697259⟩,⟨11,9,10,10299471696793⟩,⟨27,22,3,10299471682153⟩]
private theorem at3209279 : Packed 3209279 :=
  packed_of_table table3209279 (by decide +kernel) ⟨p10299471699619,p10299471699817,p10299471699233,p10299471699571,p10299471691919,p10299471697259,p10299471696793,p10299471682153,True.intro⟩ (by decide +kernel)

theorem span3209279 {m : ℕ} (lo : 3209279 ≤ m) (hi : m < 3209281) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209279
  · simpa only [same] using at3209279
  · exact False.elim (no_prime_in_gap (start:=3209280) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3209281 : List Entry := [⟨2,4,7,10299484536791⟩,⟨3,2,3,10299484536959⟩,⟨11,10,6,10299484536853⟩,⟨27,7,9,10299484535819⟩,⟨2,17,10,10299484532341⟩,⟨3,6,4,10299484536947⟩,⟨11,15,5,10299484536337⟩,⟨27,18,2,10299484534403⟩]
private theorem at3209281 : Packed 3209281 :=
  packed_of_table table3209281 (by decide +kernel) ⟨p10299484536791,p10299484536959,p10299484536853,p10299484535819,p10299484532341,p10299484536947,p10299484536337,p10299484534403,True.intro⟩ (by decide +kernel)

theorem span3209281 {m : ℕ} (lo : 3209281 ≤ m) (hi : m < 3209293) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209281
  · simpa only [same] using at3209281
  · exact False.elim (no_prime_in_gap (start:=3209282) (ds:=[2,3,2,5,2,109,2,3,2,179,2]) (by decide +kernel) (by omega) hi prime)

private def table3209293 : List Entry := [⟨2,2,7,10299561559681⟩,⟨3,14,6,10299561559411⟩,⟨11,10,3,10299561559801⟩,⟨27,7,9,10299561558707⟩,⟨2,17,10,10299561555229⟩,⟨3,15,2,10299561559241⟩,⟨11,18,5,10299561557251⟩,⟨27,21,4,10299561548921⟩]
private theorem at3209293 : Packed 3209293 :=
  packed_of_table table3209293 (by decide +kernel) ⟨p10299561559681,p10299561559411,p10299561559801,p10299561558707,p10299561555229,p10299561559241,p10299561557251,p10299561548921,True.intro⟩ (by decide +kernel)

theorem span3209293 {m : ℕ} (lo : 3209293 ≤ m) (hi : m < 3209317) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209293
  · simpa only [same] using at3209293
  · exact False.elim (no_prime_in_gap (start:=3209294) (ds:=[2,3,2,7,2,73,2,3,2,809,2,5,2,3,2,19,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209317 : List Entry := [⟨2,7,4,10299715606469⟩,⟨3,6,5,10299715606459⟩,⟨11,4,9,10299715605341⟩,⟨27,21,11,10299715587649⟩,⟨2,2,7,10299715606321⟩,⟨3,14,3,10299715606111⟩,⟨11,17,6,10299715604839⟩,⟨27,13,12,10299715585547⟩]
private theorem at3209317 : Packed 3209317 :=
  packed_of_table table3209317 (by decide +kernel) ⟨p10299715606469,p10299715606459,p10299715605341,p10299715587649,p10299715606321,p10299715606111,p10299715604839,p10299715585547,True.intro⟩ (by decide +kernel)

theorem span3209317 {m : ℕ} (lo : 3209317 ≤ m) (hi : m < 3209321) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209317
  · simpa only [same] using at3209317
  · exact False.elim (no_prime_in_gap (start:=3209318) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209321 : List Entry := [⟨2,5,4,10299741281029⟩,⟨3,2,6,10299741280979⟩,⟨11,9,5,10299741280993⟩,⟨27,15,2,10299741280457⟩,⟨2,7,8,10299741280589⟩,⟨3,11,9,10299741279799⟩,⟨11,12,11,10299741272987⟩,⟨27,19,3,10299741276883⟩]
private theorem at3209321 : Packed 3209321 :=
  packed_of_table table3209321 (by decide +kernel) ⟨p10299741281029,p10299741280979,p10299741280993,p10299741280457,p10299741280589,p10299741279799,p10299741272987,p10299741276883,True.intro⟩ (by decide +kernel)

theorem span3209321 {m : ℕ} (lo : 3209321 ≤ m) (hi : m < 3209329) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209321
  · simpa only [same] using at3209321
  · exact False.elim (no_prime_in_gap (start:=3209322) (ds:=[2,13,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3209329 : List Entry := [⟨2,2,7,10299792630073⟩,⟨3,6,4,10299792630227⟩,⟨11,10,6,10299792630133⟩,⟨27,21,5,10299792619297⟩,⟨2,13,8,10299792629569⟩,⟨3,11,3,10299792630151⟩,⟨11,15,2,10299792629641⟩,⟨27,22,9,10299792611401⟩]
private theorem at3209329 : Packed 3209329 :=
  packed_of_table table3209329 (by decide +kernel) ⟨p10299792630073,p10299792630227,p10299792630133,p10299792619297,p10299792629569,p10299792630151,p10299792629641,p10299792611401,True.intro⟩ (by decide +kernel)

theorem span3209329 {m : ℕ} (lo : 3209329 ≤ m) (hi : m < 3209333) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209329
  · simpa only [same] using at3209329
  · exact False.elim (no_prime_in_gap (start:=3209330) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209333 : List Entry := [⟨2,17,2,10299818303293⟩,⟨3,6,5,10299818304859⟩,⟨11,9,7,10299818304697⟩,⟨27,18,10,10299818299307⟩,⟨2,8,11,10299818296949⟩,⟨3,10,3,10299818304833⟩,⟨11,16,9,10299818302757⟩,⟨27,4,12,10299818284177⟩]
private theorem at3209333 : Packed 3209333 :=
  packed_of_table table3209333 (by decide +kernel) ⟨p10299818303293,p10299818304859,p10299818304697,p10299818299307,p10299818296949,p10299818304833,p10299818302757,p10299818284177,True.intro⟩ (by decide +kernel)

theorem span3209333 {m : ℕ} (lo : 3209333 ≤ m) (hi : m < 3209341) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209333
  · simpa only [same] using at3209333
  · exact False.elim (no_prime_in_gap (start:=3209334) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209341 : List Entry := [⟨2,2,5,10299869654257⟩,⟨3,3,8,10299869653841⟩,⟨11,4,9,10299869653133⟩,⟨27,14,6,10299869653867⟩,⟨2,20,2,10299869647517⟩,⟨3,15,10,10299869650649⟩,⟨11,5,12,10299869633551⟩,⟨27,17,3,10299869652707⟩]
private theorem at3209341 : Packed 3209341 :=
  packed_of_table table3209341 (by decide +kernel) ⟨p10299869654257,p10299869653841,p10299869653133,p10299869653867,p10299869647517,p10299869650649,p10299869633551,p10299869652707,True.intro⟩ (by decide +kernel)

theorem span3209341 {m : ℕ} (lo : 3209341 ≤ m) (hi : m < 3209363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209341
  · simpa only [same] using at3209341
  · exact False.elim (no_prime_in_gap (start:=3209342) (ds:=[2,3,2,5,2,19,2,3,2,23,2,7,2,3,2,41,2,1499,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209363 : List Entry := [⟨2,10,5,10300010865691⟩,⟨3,14,9,10300010864239⟩,⟨11,3,8,10300010865337⟩,⟨27,18,2,10300010863211⟩,⟨2,17,10,10300010861149⟩,⟨3,23,3,10300010837111⟩,⟨11,2,12,10300010845043⟩,⟨27,6,11,10300010857867⟩]
private theorem at3209363 : Packed 3209363 :=
  packed_of_table table3209363 (by decide +kernel) ⟨p10300010865691,p10300010864239,p10300010865337,p10300010863211,p10300010861149,p10300010837111,p10300010845043,p10300010857867,True.intro⟩ (by decide +kernel)

theorem span3209363 {m : ℕ} (lo : 3209363 ≤ m) (hi : m < 3209387) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209363
  · simpa only [same] using at3209363
  · exact False.elim (no_prime_in_gap (start:=3209364) (ds:=[2,5,2,3,2,131,2,11,2,3,2,5,2,103,2,3,2,7,2,947,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
