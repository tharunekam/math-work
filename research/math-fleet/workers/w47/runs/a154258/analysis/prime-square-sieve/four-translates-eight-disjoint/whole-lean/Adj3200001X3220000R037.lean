import AdjacentEightKernel
import Adj3200001X3220000P235

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3205373 : List Entry := [⟨2,5,4,10274416069117⟩,⟨3,2,6,10274416069067⟩,⟨11,15,2,10274416068529⟩,⟨27,6,7,10274416068979⟩,⟨2,14,8,10274416068313⟩,⟨3,7,9,10274416067963⟩,⟨11,12,10,10274416065971⟩,⟨27,4,12,10274416048417⟩]
private theorem at3205373 : Packed 3205373 :=
  packed_of_table table3205373 (by decide +kernel) ⟨p10274416069117,p10274416069067,p10274416068529,p10274416068979,p10274416068313,p10274416067963,p10274416065971,p10274416048417,True.intro⟩ (by decide +kernel)

theorem span3205373 {m : ℕ} (lo : 3205373 ≤ m) (hi : m < 3205393) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205373
  · simpa only [same] using at3205373
  · exact False.elim (no_prime_in_gap (start:=3205374) (ds:=[2,5,2,3,2,1031,2,233,2,3,2,5,2,53,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205393 : List Entry := [⟨2,10,4,10274544284387⟩,⟨3,11,6,10274544284299⟩,⟨11,15,2,10274544283849⟩,⟨27,9,7,10274544284273⟩,⟨2,4,10,10274544281423⟩,⟨3,19,3,10274544280267⟩,⟨11,18,5,10274544281851⟩,⟨27,7,9,10274544283307⟩]
private theorem at3205393 : Packed 3205393 :=
  packed_of_table table3205393 (by decide +kernel) ⟨p10274544284387,p10274544284299,p10274544283849,p10274544284273,p10274544281423,p10274544280267,p10274544281851,p10274544283307,True.intro⟩ (by decide +kernel)

theorem span3205393 {m : ℕ} (lo : 3205393 ≤ m) (hi : m < 3205403) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205393
  · simpa only [same] using at3205393
  · exact False.elim (no_prime_in_gap (start:=3205394) (ds:=[2,3,2,13,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205403 : List Entry := [⟨2,4,7,10274608392239⟩,⟨3,5,3,10274608392403⟩,⟨11,9,5,10274608392361⟩,⟨27,7,6,10274608392359⟩,⟨2,23,2,10274608363753⟩,⟨3,21,13,10274608327177⟩,⟨11,18,10,10274608386811⟩,⟨27,12,4,10274608392283⟩]
private theorem at3205403 : Packed 3205403 :=
  packed_of_table table3205403 (by decide +kernel) ⟨p10274608392239,p10274608392403,p10274608392361,p10274608392359,p10274608363753,p10274608327177,p10274608386811,p10274608392283,True.intro⟩ (by decide +kernel)

theorem span3205403 {m : ℕ} (lo : 3205403 ≤ m) (hi : m < 3205417) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205403
  · simpa only [same] using at3205403
  · exact False.elim (no_prime_in_gap (start:=3205404) (ds:=[2,5,2,3,2,733,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205417 : List Entry := [⟨2,5,4,10274698143877⟩,⟨3,6,2,10274698143883⟩,⟨11,9,5,10274698143841⟩,⟨27,19,3,10274698139731⟩,⟨2,7,10,10274698140853⟩,⟨3,20,12,10274698116391⟩,⟨11,10,6,10274698143781⟩,⟨27,21,7,10274698132801⟩]
private theorem at3205417 : Packed 3205417 :=
  packed_of_table table3205417 (by decide +kernel) ⟨p10274698143877,p10274698143883,p10274698143841,p10274698139731,p10274698140853,p10274698116391,p10274698143781,p10274698132801,True.intro⟩ (by decide +kernel)

theorem span3205417 {m : ℕ} (lo : 3205417 ≤ m) (hi : m < 3205427) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205417
  · simpa only [same] using at3205417
  · exact False.elim (no_prime_in_gap (start:=3205418) (ds:=[2,3,2,37,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205427 : List Entry := [⟨2,4,2,10274762252327⟩,⟨3,18,5,10274762249723⟩,⟨11,7,6,10274762252263⟩,⟨27,12,8,10274762251771⟩,⟨2,16,10,10274762248319⟩,⟨3,23,9,10274762222519⟩,⟨11,2,12,10274762231603⟩,⟨27,3,11,10274762244433⟩]
private theorem at3205427 : Packed 3205427 :=
  packed_of_table table3205427 (by decide +kernel) ⟨p10274762252327,p10274762249723,p10274762252263,p10274762251771,p10274762248319,p10274762222519,p10274762231603,p10274762244433,True.intro⟩ (by decide +kernel)

theorem span3205427 {m : ℕ} (lo : 3205427 ≤ m) (hi : m < 3205429) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205427
  · simpa only [same] using at3205427
  · exact False.elim (no_prime_in_gap (start:=3205428) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3205429 : List Entry := [⟨2,2,4,10274775074033⟩,⟨3,7,3,10274775074027⟩,⟨11,12,2,10274775073907⟩,⟨27,14,6,10274775073627⟩,⟨2,4,11,10274775066119⟩,⟨3,21,5,10274775063073⟩,⟨11,17,9,10274775071299⟩,⟨27,15,7,10274775073289⟩]
private theorem at3205429 : Packed 3205429 :=
  packed_of_table table3205429 (by decide +kernel) ⟨p10274775074033,p10274775074027,p10274775073907,p10274775073627,p10274775066119,p10274775063073,p10274775071299,p10274775073289,True.intro⟩ (by decide +kernel)

theorem span3205429 {m : ℕ} (lo : 3205429 ≤ m) (hi : m < 3205453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205429
  · simpa only [same] using at3205429
  · exact False.elim (no_prime_in_gap (start:=3205430) (ds:=[2,3,2,7,2,5,2,3,2,131,2,23,2,3,2,5,2,7,2,3,2,787,2]) (by decide +kernel) (by omega) hi prime)

private def table3205453 : List Entry := [⟨2,2,7,10274928935041⟩,⟨3,9,5,10274928935153⟩,⟨11,7,9,10274928934051⟩,⟨27,11,6,10274928935083⟩,⟨2,19,4,10274928931021⟩,⟨3,6,8,10274928934763⟩,⟨11,18,10,10274928929611⟩,⟨27,13,12,10274928914267⟩]
private theorem at3205453 : Packed 3205453 :=
  packed_of_table table3205453 (by decide +kernel) ⟨p10274928935041,p10274928935153,p10274928934051,p10274928935083,p10274928931021,p10274928934763,p10274928929611,p10274928914267,True.intro⟩ (by decide +kernel)

theorem span3205453 {m : ℕ} (lo : 3205453 ≤ m) (hi : m < 3205459) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205453
  · simpa only [same] using at3205453
  · exact False.elim (no_prime_in_gap (start:=3205454) (ds:=[2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3205459 : List Entry := [⟨2,5,4,10274967400669⟩,⟨3,7,3,10274967400667⟩,⟨11,17,9,10274967397939⟩,⟨27,15,5,10274967400073⟩,⟨2,8,7,10274967400493⟩,⟨3,11,6,10274967400531⟩,⟨11,18,10,10274967395083⟩,⟨27,19,12,10274967375791⟩]
private theorem at3205459 : Packed 3205459 :=
  packed_of_table table3205459 (by decide +kernel) ⟨p10274967400669,p10274967400667,p10274967397939,p10274967400073,p10274967400493,p10274967400531,p10274967395083,p10274967375791,True.intro⟩ (by decide +kernel)

theorem span3205459 {m : ℕ} (lo : 3205459 ≤ m) (hi : m < 3205507) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205459
  · simpa only [same] using at3205459
  · exact False.elim (no_prime_in_gap (start:=3205460) (ds:=[2,3,2,103,2,5,2,3,2,17,2,19,2,3,2,5,2,11,2,3,2,67,2,1223,2,3,2,23,2,7,2,3,2,31,2,5,2,3,2,11,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205507 : List Entry := [⟨2,11,4,10275275126953⟩,⟨3,9,7,10275275126849⟩,⟨11,12,5,10275275126891⟩,⟨27,21,2,10275275116129⟩,⟨2,2,11,10275275119129⟩,⟨3,18,10,10275275121443⟩,⟨11,15,8,10275275126009⟩,⟨27,22,9,10275275108209⟩]
private theorem at3205507 : Packed 3205507 :=
  packed_of_table table3205507 (by decide +kernel) ⟨p10275275126953,p10275275126849,p10275275126891,p10275275116129,p10275275119129,p10275275121443,p10275275126009,p10275275108209,True.intro⟩ (by decide +kernel)

theorem span3205507 {m : ℕ} (lo : 3205507 ≤ m) (hi : m < 3205519) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205507
  · simpa only [same] using at3205507
  · exact False.elim (no_prime_in_gap (start:=3205508) (ds:=[2,3,2,359,2,89,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205519 : List Entry := [⟨2,14,4,10275352058977⟩,⟨3,9,11,10275352051409⟩,⟨11,12,2,10275352059227⟩,⟨27,17,3,10275352057787⟩,⟨2,4,13,10275352005071⟩,⟨3,21,7,10275352048249⟩,⟨11,3,8,10275352058929⟩,⟨27,18,5,10275352056779⟩]
private theorem at3205519 : Packed 3205519 :=
  packed_of_table table3205519 (by decide +kernel) ⟨p10275352058977,p10275352051409,p10275352059227,p10275352057787,p10275352005071,p10275352048249,p10275352058929,p10275352056779,True.intro⟩ (by decide +kernel)

theorem span3205519 {m : ℕ} (lo : 3205519 ≤ m) (hi : m < 3205523) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205519
  · simpa only [same] using at3205519
  · exact False.elim (no_prime_in_gap (start:=3205520) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
