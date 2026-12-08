import AdjacentEightKernel
import Adj3200001X3220000P302
import Adj3200001X3220000P303

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217219 : List Entry := [⟨2,2,5,10350498093937⟩,⟨3,21,10,10350498079993⟩,⟨11,10,3,10350498093913⟩,⟨27,5,6,10350498093919⟩,⟨2,7,11,10350498086029⟩,⟨3,24,4,10350498047587⟩,⟨11,9,7,10350498093769⟩,⟨27,18,2,10350498091403⟩]
private theorem at3217219 : Packed 3217219 :=
  packed_of_table table3217219 (by decide +kernel) ⟨p10350498093937,p10350498079993,p10350498093913,p10350498093919,p10350498086029,p10350498047587,p10350498093769,p10350498091403,True.intro⟩ (by decide +kernel)

theorem span3217219 {m : ℕ} (lo : 3217219 ≤ m) (hi : m < 3217241) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217219
  · simpa only [same] using at3217219
  · exact False.elim (no_prime_in_gap (start:=3217220) (ds:=[2,3,2,71,2,5,2,3,2,41,2,29,2,3,2,5,2,811,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217241 : List Entry := [⟨2,4,2,10350639652079⟩,⟨3,21,8,10350639640697⟩,⟨11,2,6,10350639652027⟩,⟨27,13,3,10350639651871⟩,⟨2,16,5,10350639651071⟩,⟨3,11,12,10350639631259⟩,⟨11,9,13,10350639597769⟩,⟨27,5,9,10350639650947⟩]
private theorem at3217241 : Packed 3217241 :=
  packed_of_table table3217241 (by decide +kernel) ⟨p10350639652079,p10350639640697,p10350639652027,p10350639651871,p10350639651071,p10350639631259,p10350639597769,p10350639650947,True.intro⟩ (by decide +kernel)

theorem span3217241 {m : ℕ} (lo : 3217241 ≤ m) (hi : m < 3217243) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217241
  · simpa only [same] using at3217241
  · exact False.elim (no_prime_in_gap (start:=3217242) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3217243 : List Entry := [⟨2,7,7,10350652520869⟩,⟨3,6,2,10350652521043⟩,⟨11,3,8,10350652520617⟩,⟨27,5,6,10350652521007⟩,⟨2,13,4,10350652520809⟩,⟨3,11,3,10350652520959⟩,⟨11,16,9,10350652518917⟩,⟨27,18,11,10350652510571⟩]
private theorem at3217243 : Packed 3217243 :=
  packed_of_table table3217243 (by decide +kernel) ⟨p10350652520869,p10350652521043,p10350652520617,p10350652521007,p10350652520809,p10350652520959,p10350652518917,p10350652510571,True.intro⟩ (by decide +kernel)

theorem span3217243 {m : ℕ} (lo : 3217243 ≤ m) (hi : m < 3217297) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217243
  · simpa only [same] using at3217243
  · exact False.elim (no_prime_in_gap (start:=3217244) (ds:=[2,3,2,11,2,7,2,3,2,13,2,5,2,3,2,53,2,37,2,3,2,5,2,17,2,3,2,227,2,31,2,3,2,7,2,13,2,3,2,1049,2,5,2,3,2,19,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3217297 : List Entry := [⟨2,16,2,10350999985223⟩,⟨3,6,5,10350999986179⟩,⟨11,4,6,10350999986153⟩,⟨27,12,4,10350999986083⟩,⟨2,7,10,10350999983173⟩,⟨3,14,3,10350999985831⟩,⟨11,9,7,10350999986017⟩,⟨27,13,9,10350999984847⟩]
private theorem at3217297 : Packed 3217297 :=
  packed_of_table table3217297 (by decide +kernel) ⟨p10350999985223,p10350999986179,p10350999986153,p10350999986083,p10350999983173,p10350999985831,p10350999986017,p10350999984847,True.intro⟩ (by decide +kernel)

theorem span3217297 {m : ℕ} (lo : 3217297 ≤ m) (hi : m < 3217307) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217297
  · simpa only [same] using at3217297
  · exact False.elim (no_prime_in_gap (start:=3217298) (ds:=[2,3,2,17,2,43,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217307 : List Entry := [⟨2,4,5,10351064332223⟩,⟨3,5,6,10351064332183⟩,⟨11,15,2,10351064331649⟩,⟨27,6,8,10351064331827⟩,⟨2,20,7,10351064325317⟩,⟨3,11,9,10351064331007⟩,⟨11,16,3,10351064331269⟩,⟨27,3,11,10351064324353⟩]
private theorem at3217307 : Packed 3217307 :=
  packed_of_table table3217307 (by decide +kernel) ⟨p10351064332223,p10351064332183,p10351064331649,p10351064331827,p10351064325317,p10351064331007,p10351064331269,p10351064324353,True.intro⟩ (by decide +kernel)

theorem span3217307 {m : ℕ} (lo : 3217307 ≤ m) (hi : m < 3217321) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217307
  · simpa only [same] using at3217307
  · exact False.elim (no_prime_in_gap (start:=3217308) (ds:=[2,23,2,3,2,11,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3217321 : List Entry := [⟨2,4,2,10351154417039⟩,⟨3,3,5,10351154417017⟩,⟨11,17,9,10351154414299⟩,⟨27,7,6,10351154416991⟩,⟨2,2,7,10351154416873⟩,⟨3,22,3,10351154399329⟩,⟨11,9,11,10351154409097⟩,⟨27,19,12,10351154392151⟩]
private theorem at3217321 : Packed 3217321 :=
  packed_of_table table3217321 (by decide +kernel) ⟨p10351154417039,p10351154417017,p10351154414299,p10351154416991,p10351154416873,p10351154399329,p10351154409097,p10351154392151,True.intro⟩ (by decide +kernel)

theorem span3217321 {m : ℕ} (lo : 3217321 ≤ m) (hi : m < 3217337) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217321
  · simpa only [same] using at3217321
  · exact False.elim (no_prime_in_gap (start:=3217322) (ds:=[2,3,2,5,2,19,2,3,2,13,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217337 : List Entry := [⟨2,11,8,10351257371041⟩,⟨3,15,7,10351257370793⟩,⟨11,17,3,10351257369979⟩,⟨27,12,4,10351257371443⟩,⟨2,16,2,10351257370583⟩,⟨3,18,10,10351257365963⟩,⟨11,20,6,10351257364751⟩,⟨27,2,9,10351257370439⟩]
private theorem at3217337 : Packed 3217337 :=
  packed_of_table table3217337 (by decide +kernel) ⟨p10351257371041,p10351257370793,p10351257369979,p10351257371443,p10351257370583,p10351257365963,p10351257364751,p10351257370439,True.intro⟩ (by decide +kernel)

theorem span3217337 {m : ℕ} (lo : 3217337 ≤ m) (hi : m < 3217343) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217337
  · simpa only [same] using at3217337
  · exact False.elim (no_prime_in_gap (start:=3217338) (ds:=[2,337,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217343 : List Entry := [⟨2,2,4,10351295979641⟩,⟨3,3,8,10351295979209⟩,⟨11,9,7,10351295979457⟩,⟨27,16,12,10351295957953⟩,⟨2,7,10,10351295976613⟩,⟨3,27,2,10351295783233⟩,⟨11,20,3,10351295972891⟩,⟨27,29,9,10351295464291⟩]
private theorem at3217343 : Packed 3217343 :=
  packed_of_table table3217343 (by decide +kernel) ⟨p10351295979641,p10351295979209,p10351295979457,p10351295957953,p10351295976613,p10351295783233,p10351295972891,p10351295464291,True.intro⟩ (by decide +kernel)

theorem span3217343 {m : ℕ} (lo : 3217343 ≤ m) (hi : m < 3217351) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217343
  · simpa only [same] using at3217343
  · exact False.elim (no_prime_in_gap (start:=3217344) (ds:=[2,5,2,3,2,829,2]) (by decide +kernel) (by omega) hi prime)

private def table3217351 : List Entry := [⟨2,7,7,10351347457021⟩,⟨3,3,5,10351347457177⟩,⟨11,6,8,10351347456763⟩,⟨27,14,3,10351347456847⟩,⟨2,2,11,10351347449281⟩,⟨3,12,4,10351347457051⟩,⟨11,16,6,10351347456161⟩,⟨27,5,9,10351347456067⟩]
private theorem at3217351 : Packed 3217351 :=
  packed_of_table table3217351 (by decide +kernel) ⟨p10351347457021,p10351347457177,p10351347456763,p10351347456847,p10351347449281,p10351347457051,p10351347456161,p10351347456067,True.intro⟩ (by decide +kernel)

theorem span3217351 {m : ℕ} (lo : 3217351 ≤ m) (hi : m < 3217363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217351
  · simpa only [same] using at3217351
  · exact False.elim (no_prime_in_gap (start:=3217352) (ds:=[2,3,2,5,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3217363 : List Entry := [⟨2,4,5,10351424673743⟩,⟨3,11,3,10351424673679⟩,⟨11,20,6,10351424666951⟩,⟨27,12,4,10351424673643⟩,⟨2,7,7,10351424673589⟩,⟨3,3,8,10351424673329⟩,⟨11,2,12,10351424653043⟩,⟨27,17,9,10351424671043⟩]
private theorem at3217363 : Packed 3217363 :=
  packed_of_table table3217363 (by decide +kernel) ⟨p10351424673743,p10351424673679,p10351424666951,p10351424673643,p10351424673589,p10351424673329,p10351424653043,p10351424671043,True.intro⟩ (by decide +kernel)

theorem span3217363 {m : ℕ} (lo : 3217363 ≤ m) (hi : m < 3217367) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217363
  · simpa only [same] using at3217363
  · exact False.elim (no_prime_in_gap (start:=3217364) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
