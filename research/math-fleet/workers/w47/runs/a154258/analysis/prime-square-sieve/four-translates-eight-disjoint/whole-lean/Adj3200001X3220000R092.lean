import AdjacentEightKernel
import Adj3200001X3220000P280
import Adj3200001X3220000P281

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3213439 : List Entry := [⟨2,10,2,10326190206667⟩,⟨3,2,6,10326190206659⟩,⟨11,9,10,10326190203673⟩,⟨27,13,3,10326190206511⟩,⟨2,8,7,10326190206533⟩,⟨3,12,8,10326190206139⟩,⟨11,7,15,10326189834619⟩,⟨27,11,9,10326190205503⟩]
private theorem at3213439 : Packed 3213439 :=
  packed_of_table table3213439 (by decide +kernel) ⟨p10326190206667,p10326190206659,p10326190203673,p10326190206511,p10326190206533,p10326190206139,p10326189834619,p10326190205503,True.intro⟩ (by decide +kernel)

theorem span3213439 {m : ℕ} (lo : 3213439 ≤ m) (hi : m < 3213473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213439
  · simpa only [same] using at3213439
  · exact False.elim (no_prime_in_gap (start:=3213440) (ds:=[2,3,2,53,2,5,2,3,2,1063,2,19,2,3,2,5,2,13,2,3,2,29,2,11,2,3,2,593,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213473 : List Entry := [⟨2,11,8,10326408721201⟩,⟨3,17,9,10326408718979⟩,⟨11,12,7,10326408721427⟩,⟨27,3,10,10326408718729⟩,⟨2,25,5,10326408646681⟩,⟨3,21,4,10326408710777⟩,⟨11,20,6,10326408714911⟩,⟨27,6,13,10326408667459⟩]
private theorem at3213473 : Packed 3213473 :=
  packed_of_table table3213473 (by decide +kernel) ⟨p10326408721201,p10326408718979,p10326408721427,p10326408718729,p10326408646681,p10326408710777,p10326408714911,p10326408667459,True.intro⟩ (by decide +kernel)

theorem span3213473 {m : ℕ} (lo : 3213473 ≤ m) (hi : m < 3213479) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213473
  · simpa only [same] using at3213473
  · exact False.elim (no_prime_in_gap (start:=3213474) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213479 : List Entry := [⟨2,8,7,10326447283253⟩,⟨3,21,4,10326447272489⟩,⟨11,15,5,10326447282817⟩,⟨27,10,3,10326447283409⟩,⟨2,25,2,10326447208417⟩,⟨3,9,13,10326447229121⟩,⟨11,12,10,10326447280283⟩,⟨27,2,6,10326447283403⟩]
private theorem at3213479 : Packed 3213479 :=
  packed_of_table table3213479 (by decide +kernel) ⟨p10326447283253,p10326447272489,p10326447282817,p10326447283409,p10326447208417,p10326447229121,p10326447280283,p10326447283403,True.intro⟩ (by decide +kernel)

theorem span3213479 {m : ℕ} (lo : 3213479 ≤ m) (hi : m < 3213499) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213479
  · simpa only [same] using at3213479
  · exact False.elim (no_prime_in_gap (start:=3213480) (ds:=[2,127,2,3,2,5,2,37,2,3,2,23,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3213499 : List Entry := [⟨2,5,4,10326575822989⟩,⟨3,15,2,10326575822393⟩,⟨11,8,3,10326575822987⟩,⟨27,21,5,10326575812057⟩,⟨2,7,7,10326575822821⟩,⟨3,3,11,10326575815081⟩,⟨11,2,6,10326575822947⟩,⟨27,25,9,10326575746847⟩]
private theorem at3213499 : Packed 3213499 :=
  packed_of_table table3213499 (by decide +kernel) ⟨p10326575822989,p10326575822393,p10326575822987,p10326575812057,p10326575822821,p10326575815081,p10326575822947,p10326575746847,True.intro⟩ (by decide +kernel)

theorem span3213499 {m : ℕ} (lo : 3213499 ≤ m) (hi : m < 3213559) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213499
  · simpa only [same] using at3213499
  · exact False.elim (no_prime_in_gap (start:=3213500) (ds:=[2,3,2,1399,2,5,2,3,2,13,2,7,2,3,2,5,2,101,2,3,2,67,2,89,2,3,2,17,2,11,2,3,2,73,2,5,2,3,2,7,2,61,2,3,2,5,2,601,2,3,2,11,2,7,2,3,2,229,2]) (by decide +kernel) (by omega) hi prime)

private def table3213559 : List Entry := [⟨2,4,2,10326961446479⟩,⟨3,13,6,10326961446187⟩,⟨11,9,7,10326961446289⟩,⟨27,12,8,10326961445923⟩,⟨2,17,5,10326961444861⟩,⟨3,11,9,10326961445239⟩,⟨11,15,4,10326961445873⟩,⟨27,18,11,10326961436003⟩]
private theorem at3213559 : Packed 3213559 :=
  packed_of_table table3213559 (by decide +kernel) ⟨p10326961446479,p10326961446187,p10326961446289,p10326961445923,p10326961444861,p10326961445239,p10326961445873,p10326961436003,True.intro⟩ (by decide +kernel)

theorem span3213559 {m : ℕ} (lo : 3213559 ≤ m) (hi : m < 3213589) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213559
  · simpa only [same] using at3213559
  · exact False.elim (no_prime_in_gap (start:=3213560) (ds:=[2,3,2,311,2,5,2,3,2,1531,2,313,2,3,2,5,2,29,2,3,2,7,2,23,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3213589 : List Entry := [⟨2,7,4,10327154260901⟩,⟨3,11,9,10327154259679⟩,⟨11,9,8,10327154260457⟩,⟨27,14,3,10327154260567⟩,⟨2,2,5,10327154260897⟩,⟨3,21,2,10327154249977⟩,⟨11,16,6,10327154259881⟩,⟨27,8,12,10327154240191⟩]
private theorem at3213589 : Packed 3213589 :=
  packed_of_table table3213589 (by decide +kernel) ⟨p10327154260901,p10327154259679,p10327154260457,p10327154260567,p10327154260897,p10327154249977,p10327154259881,p10327154240191,True.intro⟩ (by decide +kernel)

theorem span3213589 {m : ℕ} (lo : 3213589 ≤ m) (hi : m < 3213593) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213589
  · simpa only [same] using at3213589
  · exact False.elim (no_prime_in_gap (start:=3213590) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213593 : List Entry := [⟨2,5,4,10327179969637⟩,⟨3,11,6,10327179969499⟩,⟨11,15,11,10327179961129⟩,⟨27,7,9,10327179968507⟩,⟨2,10,5,10327179969571⟩,⟨3,17,3,10327179968051⟩,⟨11,21,8,10327179958273⟩,⟨27,6,10,10327179966643⟩]
private theorem at3213593 : Packed 3213593 :=
  packed_of_table table3213593 (by decide +kernel) ⟨p10327179969637,p10327179969499,p10327179961129,p10327179968507,p10327179969571,p10327179968051,p10327179958273,p10327179966643,True.intro⟩ (by decide +kernel)

theorem span3213593 {m : ℕ} (lo : 3213593 ≤ m) (hi : m < 3213599) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213593
  · simpa only [same] using at3213593
  · exact False.elim (no_prime_in_gap (start:=3213594) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213599 : List Entry := [⟨2,5,4,10327218532789⟩,⟨3,6,7,10327218532627⟩,⟨11,10,12,10327218512021⟩,⟨27,13,6,10327218532531⟩,⟨2,2,10,10327218529777⟩,⟨3,15,2,10327218532193⟩,⟨11,27,8,10327218335953⟩,⟨27,14,3,10327218532447⟩]
private theorem at3213599 : Packed 3213599 :=
  packed_of_table table3213599 (by decide +kernel) ⟨p10327218532789,p10327218532627,p10327218512021,p10327218532531,p10327218529777,p10327218532193,p10327218335953,p10327218532447,True.intro⟩ (by decide +kernel)

theorem span3213599 {m : ℕ} (lo : 3213599 ≤ m) (hi : m < 3213619) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213599
  · simpa only [same] using at3213599
  · exact False.elim (no_prime_in_gap (start:=3213600) (ds:=[2,887,2,3,2,5,2,113,2,3,2,479,2,13,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3213619 : List Entry := [⟨2,10,7,10327347076939⟩,⟨3,6,4,10327347077147⟩,⟨11,8,6,10327347077087⟩,⟨27,14,3,10327347076807⟩,⟨2,11,8,10327347076633⟩,⟨3,15,10,10327347073529⟩,⟨11,16,9,10327347075029⟩,⟨27,21,14,10327346924113⟩]
private theorem at3213619 : Packed 3213619 :=
  packed_of_table table3213619 (by decide +kernel) ⟨p10327347076939,p10327347077147,p10327347077087,p10327347076807,p10327347076633,p10327347073529,p10327347075029,p10327346924113,True.intro⟩ (by decide +kernel)

theorem span3213619 {m : ℕ} (lo : 3213619 ≤ m) (hi : m < 3213659) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213619
  · simpa only [same] using at3213619
  · exact False.elim (no_prime_in_gap (start:=3213620) (ds:=[2,3,2,7,2,5,2,3,2,17,2,461,2,3,2,5,2,7,2,3,2,19,2,193,2,3,2,109,2,647,2,3,2,223,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213659 : List Entry := [⟨2,5,4,10327604168269⟩,⟨3,6,7,10327604168107⟩,⟨11,7,9,10327604167123⟩,⟨27,2,6,10327604168243⟩,⟨2,17,10,10327604163661⟩,⟨3,13,3,10327604168047⟩,⟨11,11,12,10327604147467⟩,⟨27,18,11,10327604157803⟩]
private theorem at3213659 : Packed 3213659 :=
  packed_of_table table3213659 (by decide +kernel) ⟨p10327604168269,p10327604168107,p10327604167123,p10327604168243,p10327604163661,p10327604168047,p10327604147467,p10327604157803,True.intro⟩ (by decide +kernel)

theorem span3213659 {m : ℕ} (lo : 3213659 ≤ m) (hi : m < 3213689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213659
  · simpa only [same] using at3213659
  · exact False.elim (no_prime_in_gap (start:=3213660) (ds:=[2,11,2,3,2,5,2,503,2,3,2,59,2,71,2,3,2,31,2,7,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
