import AdjacentEightKernel
import Adj3200001X3220000P240

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206311 : List Entry := [⟨2,5,4,10280430228709⟩,⟨3,7,6,10280430228647⟩,⟨11,18,5,10280430226123⟩,⟨27,6,7,10280430228571⟩,⟨2,25,10,10280430150673⟩,⟨3,11,3,10280430228631⟩,⟨11,13,12,10280430207763⟩,⟨27,12,8,10280430228163⟩]
private theorem at3206311 : Packed 3206311 :=
  packed_of_table table3206311 (by decide +kernel) ⟨p10280430228709,p10280430228647,p10280430226123,p10280430228571,p10280430150673,p10280430228631,p10280430207763,p10280430228163,True.intro⟩ (by decide +kernel)

theorem span3206311 {m : ℕ} (lo : 3206311 ≤ m) (hi : m < 3206321) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206311
  · simpa only [same] using at3206311
  · exact False.elim (no_prime_in_gap (start:=3206312) (ds:=[2,3,2,5,2,191,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206321 : List Entry := [⟨2,5,4,10280494355029⟩,⟨3,9,7,10280494354841⟩,⟨11,2,6,10280494354987⟩,⟨27,11,9,10280494353823⟩,⟨2,17,5,10280494353421⟩,⟨3,19,3,10280494350859⟩,⟨11,18,10,10280494349443⟩,⟨27,22,12,10280494316621⟩]
private theorem at3206321 : Packed 3206321 :=
  packed_of_table table3206321 (by decide +kernel) ⟨p10280494355029,p10280494354841,p10280494354987,p10280494353823,p10280494353421,p10280494350859,p10280494349443,p10280494316621,True.intro⟩ (by decide +kernel)

theorem span3206321 {m : ℕ} (lo : 3206321 ≤ m) (hi : m < 3206339) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206321
  · simpa only [same] using at3206321
  · exact False.elim (no_prime_in_gap (start:=3206322) (ds:=[2,41,2,3,2,29,2,7,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206339 : List Entry := [⟨2,5,8,10280609782477⟩,⟨3,14,9,10280609781391⟩,⟨11,10,6,10280609782813⟩,⟨27,21,7,10280609771833⟩,⟨2,7,11,10280609774989⟩,⟨3,9,14,10280609640761⟩,⟨11,15,2,10280609782321⟩,⟨27,19,12,10280609758031⟩]
private theorem at3206339 : Packed 3206339 :=
  packed_of_table table3206339 (by decide +kernel) ⟨p10280609782477,p10280609781391,p10280609782813,p10280609771833,p10280609774989,p10280609640761,p10280609782321,p10280609758031,True.intro⟩ (by decide +kernel)

theorem span3206339 {m : ℕ} (lo : 3206339 ≤ m) (hi : m < 3206347) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206339
  · simpa only [same] using at3206339
  · exact False.elim (no_prime_in_gap (start:=3206340) (ds:=[2,53,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206347 : List Entry := [⟨2,4,5,10280661084383⟩,⟨3,17,6,10280661082751⟩,⟨11,9,4,10280661084377⟩,⟨27,7,9,10280661083267⟩,⟨2,11,8,10280661083881⟩,⟨3,18,7,10280661081659⟩,⟨11,10,3,10280661084361⟩,⟨27,3,11,10280661076513⟩]
private theorem at3206347 : Packed 3206347 :=
  packed_of_table table3206347 (by decide +kernel) ⟨p10280661084383,p10280661082751,p10280661084377,p10280661083267,p10280661083881,p10280661081659,p10280661084361,p10280661076513,True.intro⟩ (by decide +kernel)

theorem span3206347 {m : ℕ} (lo : 3206347 ≤ m) (hi : m < 3206363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206347
  · simpa only [same] using at3206347
  · exact False.elim (no_prime_in_gap (start:=3206348) (ds:=[2,3,2,593,2,17,2,3,2,7,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206363 : List Entry := [⟨2,4,5,10280763687743⟩,⟨3,11,3,10280763687679⟩,⟨11,16,9,10280763685637⟩,⟨27,12,4,10280763687643⟩,⟨2,17,10,10280763683149⟩,⟨3,10,6,10280763687653⟩,⟨11,24,7,10280763641243⟩,⟨27,6,8,10280763687347⟩]
private theorem at3206363 : Packed 3206363 :=
  packed_of_table table3206363 (by decide +kernel) ⟨p10280763687743,p10280763687679,p10280763685637,p10280763687643,p10280763683149,p10280763687653,p10280763641243,p10280763687347,True.intro⟩ (by decide +kernel)

theorem span3206363 {m : ℕ} (lo : 3206363 ≤ m) (hi : m < 3206377) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206363
  · simpa only [same] using at3206363
  · exact False.elim (no_prime_in_gap (start:=3206364) (ds:=[2,5,2,3,2,127,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206377 : List Entry := [⟨2,4,2,10280853466127⟩,⟨3,2,6,10280853466067⟩,⟨11,6,8,10280853465691⟩,⟨27,18,10,10280853460547⟩,⟨2,13,4,10280853465889⟩,⟨3,9,7,10280853465929⟩,⟨11,10,9,10280853464929⟩,⟨27,22,3,10280853448441⟩]
private theorem at3206377 : Packed 3206377 :=
  packed_of_table table3206377 (by decide +kernel) ⟨p10280853466127,p10280853466067,p10280853465691,p10280853460547,p10280853465889,p10280853465929,p10280853464929,p10280853448441,True.intro⟩ (by decide +kernel)

theorem span3206377 {m : ℕ} (lo : 3206377 ≤ m) (hi : m < 3206393) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206377
  · simpa only [same] using at3206377
  · exact False.elim (no_prime_in_gap (start:=3206378) (ds:=[2,3,2,43,2,19,2,3,2,17,2,577,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206393 : List Entry := [⟨2,11,4,10280956070353⟩,⟨3,6,8,10280956070003⟩,⟨11,9,5,10280956070401⟩,⟨27,15,7,10280956069697⟩,⟨2,4,11,10280956062527⟩,⟨3,13,9,10280956069063⟩,⟨11,16,3,10280956069469⟩,⟨27,22,6,10280956052701⟩]
private theorem at3206393 : Packed 3206393 :=
  packed_of_table table3206393 (by decide +kernel) ⟨p10280956070353,p10280956070003,p10280956070401,p10280956069697,p10280956062527,p10280956069063,p10280956069469,p10280956052701,True.intro⟩ (by decide +kernel)

theorem span3206393 {m : ℕ} (lo : 3206393 ≤ m) (hi : m < 3206417) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206393
  · simpa only [same] using at3206393
  · exact False.elim (no_prime_in_gap (start:=3206394) (ds:=[2,5,2,3,2,7,2,11,2,3,2,5,2,23,2,3,2,13,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206417 : List Entry := [⟨2,16,2,10281109976903⟩,⟨3,12,4,10281109977739⟩,⟨11,9,5,10281109977841⟩,⟨27,13,3,10281109977679⟩,⟨2,4,13,10281109923599⟩,⟨3,7,9,10281109976723⟩,⟨11,10,12,10281109957109⟩,⟨27,25,6,10281109902827⟩]
private theorem at3206417 : Packed 3206417 :=
  packed_of_table table3206417 (by decide +kernel) ⟨p10281109976903,p10281109977739,p10281109977841,p10281109977679,p10281109923599,p10281109976723,p10281109957109,p10281109902827,True.intro⟩ (by decide +kernel)

theorem span3206417 {m : ℕ} (lo : 3206417 ≤ m) (hi : m < 3206429) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206417
  · simpa only [same] using at3206417
  · exact False.elim (no_prime_in_gap (start:=3206418) (ds:=[2,67,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206429 : List Entry := [⟨2,2,4,10281186932033⟩,⟨3,11,6,10281186931891⟩,⟨11,9,8,10281186931577⟩,⟨27,7,9,10281186930899⟩,⟨2,16,5,10281186931031⟩,⟨3,6,7,10281186931867⟩,⟨11,17,3,10281186930451⟩,⟨27,15,11,10281186923537⟩]
private theorem at3206429 : Packed 3206429 :=
  packed_of_table table3206429 (by decide +kernel) ⟨p10281186932033,p10281186931891,p10281186931577,p10281186930899,p10281186931031,p10281186931867,p10281186930451,p10281186923537,True.intro⟩ (by decide +kernel)

theorem span3206429 {m : ℕ} (lo : 3206429 ≤ m) (hi : m < 3206471) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206429
  · simpa only [same] using at3206429
  · exact False.elim (no_prime_in_gap (start:=3206430) (ds:=[2,71,2,3,2,5,2,13,2,3,2,7,2,29,2,3,2,53,2,1091,2,3,2,23,2,5,2,3,2,19,2,1229,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206471 : List Entry := [⟨2,8,5,10281456273797⟩,⟨3,2,6,10281456273779⟩,⟨11,17,3,10281456272251⟩,⟨27,24,4,10281456227491⟩,⟨2,10,2,10281456273787⟩,⟨3,15,10,10281456270209⟩,⟨11,26,9,10281456151303⟩,⟨27,3,13,10281456219577⟩]
private theorem at3206471 : Packed 3206471 :=
  packed_of_table table3206471 (by decide +kernel) ⟨p10281456273797,p10281456273779,p10281456272251,p10281456227491,p10281456273787,p10281456270209,p10281456151303,p10281456219577,True.intro⟩ (by decide +kernel)

theorem span3206471 {m : ℕ} (lo : 3206471 ≤ m) (hi : m < 3206477) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206471
  · simpa only [same] using at3206471
  · exact False.elim (no_prime_in_gap (start:=3206472) (ds:=[2,59,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
