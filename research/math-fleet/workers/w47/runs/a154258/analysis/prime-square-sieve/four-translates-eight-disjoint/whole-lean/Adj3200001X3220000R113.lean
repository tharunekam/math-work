import AdjacentEightKernel
import Adj3200001X3220000P298
import Adj3200001X3220000P299

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216487 : List Entry := [⟨2,2,8,10345788620729⟩,⟨3,9,2,10345788621137⟩,⟨11,16,6,10345788620129⟩,⟨27,19,9,10345788615859⟩,⟨2,17,5,10345788619549⟩,⟨3,11,12,10345788600347⟩,⟨11,18,7,10345788618427⟩,⟨27,26,3,10345788499799⟩]
private theorem at3216487 : Packed 3216487 :=
  packed_of_table table3216487 (by decide +kernel) ⟨p10345788620729,p10345788621137,p10345788620129,p10345788615859,p10345788619549,p10345788600347,p10345788618427,p10345788499799,True.intro⟩ (by decide +kernel)

theorem span3216487 {m : ℕ} (lo : 3216487 ≤ m) (hi : m < 3216497) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216487
  · simpa only [same] using at3216487
  · exact False.elim (no_prime_in_gap (start:=3216488) (ds:=[2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216497 : List Entry := [⟨2,7,10,10345852947973⟩,⟨3,14,6,10345852950571⟩,⟨11,15,2,10345852950409⟩,⟨27,9,7,10345852950833⟩,⟨2,2,11,10345852943089⟩,⟨3,19,3,10345852946827⟩,⟨11,18,5,10345852948411⟩,⟨27,11,9,10345852949791⟩]
private theorem at3216497 : Packed 3216497 :=
  packed_of_table table3216497 (by decide +kernel) ⟨p10345852947973,p10345852950571,p10345852950409,p10345852950833,p10345852943089,p10345852946827,p10345852948411,p10345852949791,True.intro⟩ (by decide +kernel)

theorem span3216497 {m : ℕ} (lo : 3216497 ≤ m) (hi : m < 3216509) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216497
  · simpa only [same] using at3216497
  · exact False.elim (no_prime_in_gap (start:=3216498) (ds:=[2,11,2,3,2,59,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216509 : List Entry := [⟨2,10,4,10345930147019⟩,⟨3,13,6,10345930146787⟩,⟨11,15,7,10345930146313⟩,⟨27,9,2,10345930147073⟩,⟨2,8,10,10345930144037⟩,⟨3,17,3,10345930145483⟩,⟨11,18,5,10345930144483⟩,⟨27,2,9,10345930145951⟩]
private theorem at3216509 : Packed 3216509 :=
  packed_of_table table3216509 (by decide +kernel) ⟨p10345930147019,p10345930146787,p10345930146313,p10345930147073,p10345930144037,p10345930145483,p10345930144483,p10345930145951,True.intro⟩ (by decide +kernel)

theorem span3216509 {m : ℕ} (lo : 3216509 ≤ m) (hi : m < 3216511) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216509
  · simpa only [same] using at3216509
  · exact False.elim (no_prime_in_gap (start:=3216510) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216511 : List Entry := [⟨2,10,8,10345943012627⟩,⟨3,19,3,10345943008939⟩,⟨11,18,2,10345943010547⟩,⟨27,13,6,10345943012851⟩,⟨2,8,10,10345943010077⟩,⟨3,3,13,10345942958833⟩,⟨11,14,12,10345942992019⟩,⟨27,6,11,10345943005219⟩]
private theorem at3216511 : Packed 3216511 :=
  packed_of_table table3216511 (by decide +kernel) ⟨p10345943012627,p10345943008939,p10345943010547,p10345943012851,p10345943010077,p10345942958833,p10345942992019,p10345943005219,True.intro⟩ (by decide +kernel)

theorem span3216511 {m : ℕ} (lo : 3216511 ≤ m) (hi : m < 3216523) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216511
  · simpa only [same] using at3216511
  · exact False.elim (no_prime_in_gap (start:=3216512) (ds:=[2,3,2,5,2,53,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3216523 : List Entry := [⟨2,17,5,10346020207909⟩,⟨3,5,3,10346020209523⟩,⟨11,15,2,10346020208929⟩,⟨27,12,8,10346020208971⟩,⟨2,4,10,10346020206503⟩,⟨3,3,11,10346020201609⟩,⟨11,7,9,10346020208371⟩,⟨27,18,7,10346020206803⟩]
private theorem at3216523 : Packed 3216523 :=
  packed_of_table table3216523 (by decide +kernel) ⟨p10346020207909,p10346020209523,p10346020208929,p10346020208971,p10346020206503,p10346020201609,p10346020208371,p10346020206803,True.intro⟩ (by decide +kernel)

theorem span3216523 {m : ℕ} (lo : 3216523 ≤ m) (hi : m < 3216559) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216523
  · simpa only [same] using at3216523
  · exact False.elim (no_prime_in_gap (start:=3216524) (ds:=[2,3,2,23,2,19,2,3,2,751,2,5,2,3,2,47,2,491,2,3,2,5,2,101,2,3,2,13,2,17,2,3,2,569,2]) (by decide +kernel) (by omega) hi prime)

private def table3216559 : List Entry := [⟨2,17,4,10346251798877⟩,⟨3,12,8,10346251799899⟩,⟨11,10,6,10346251800373⟩,⟨27,5,9,10346251799347⟩,⟨2,2,10,10346251797457⟩,⟨3,19,12,10346251775567⟩,⟨11,9,7,10346251800289⟩,⟨27,18,5,10346251797899⟩]
private theorem at3216559 : Packed 3216559 :=
  packed_of_table table3216559 (by decide +kernel) ⟨p10346251798877,p10346251799899,p10346251800373,p10346251799347,p10346251797457,p10346251775567,p10346251800289,p10346251797899,True.intro⟩ (by decide +kernel)

theorem span3216559 {m : ℕ} (lo : 3216559 ≤ m) (hi : m < 3216569) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216559
  · simpa only [same] using at3216559
  · exact False.elim (no_prime_in_gap (start:=3216560) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216569 : List Entry := [⟨2,2,8,10346316131321⟩,⟨3,7,6,10346316131687⟩,⟨11,18,2,10346316129187⟩,⟨27,14,3,10346316131407⟩,⟨2,16,5,10346316130751⟩,⟨3,12,4,10346316131611⟩,⟨11,9,11,10346316123817⟩,⟨27,13,9,10346316130399⟩]
private theorem at3216569 : Packed 3216569 :=
  packed_of_table table3216569 (by decide +kernel) ⟨p10346316131321,p10346316131687,p10346316129187,p10346316131407,p10346316130751,p10346316131611,p10346316123817,p10346316130399,True.intro⟩ (by decide +kernel)

theorem span3216569 {m : ℕ} (lo : 3216569 ≤ m) (hi : m < 3216571) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216569
  · simpa only [same] using at3216569
  · exact False.elim (no_prime_in_gap (start:=3216570) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216571 : List Entry := [⟨2,4,11,10346328990119⟩,⟨3,6,7,10346328997867⟩,⟨11,9,5,10346328997993⟩,⟨27,12,8,10346328997483⟩,⟨2,23,10,10346328966361⟩,⟨3,13,6,10346328997747⟩,⟨11,18,4,10346328995459⟩,⟨27,2,9,10346328996911⟩]
private theorem at3216571 : Packed 3216571 :=
  packed_of_table table3216571 (by decide +kernel) ⟨p10346328990119,p10346328997867,p10346328997993,p10346328997483,p10346328966361,p10346328997747,p10346328995459,p10346328996911,True.intro⟩ (by decide +kernel)

theorem span3216571 {m : ℕ} (lo : 3216571 ≤ m) (hi : m < 3216581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216571
  · simpa only [same] using at3216571
  · exact False.elim (no_prime_in_gap (start:=3216572) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216581 : List Entry := [⟨2,5,4,10346393329549⟩,⟨3,2,6,10346393329499⟩,⟨11,9,7,10346393329369⟩,⟨27,6,11,10346393321659⟩,⟨2,10,2,10346393329507⟩,⟨3,15,10,10346393325929⟩,⟨11,16,9,10346393327429⟩,⟨27,21,8,10346393318201⟩]
private theorem at3216581 : Packed 3216581 :=
  packed_of_table table3216581 (by decide +kernel) ⟨p10346393329549,p10346393329499,p10346393329369,p10346393321659,p10346393329507,p10346393325929,p10346393327429,p10346393318201,True.intro⟩ (by decide +kernel)

theorem span3216581 {m : ℕ} (lo : 3216581 ≤ m) (hi : m < 3216583) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216581
  · simpa only [same] using at3216581
  · exact False.elim (no_prime_in_gap (start:=3216582) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216583 : List Entry := [⟨2,4,5,10346406195863⟩,⟨3,9,7,10346406195689⟩,⟨11,10,3,10346406195841⟩,⟨27,6,10,10346406192883⟩,⟨2,13,8,10346406195217⟩,⟨3,17,9,10346406193139⟩,⟨11,20,6,10346406189071⟩,⟨27,21,2,10346406184969⟩]
private theorem at3216583 : Packed 3216583 :=
  packed_of_table table3216583 (by decide +kernel) ⟨p10346406195863,p10346406195689,p10346406195841,p10346406192883,p10346406195217,p10346406193139,p10346406189071,p10346406184969,True.intro⟩ (by decide +kernel)

theorem span3216583 {m : ℕ} (lo : 3216583 ≤ m) (hi : m < 3216601) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216583
  · simpa only [same] using at3216583
  · exact False.elim (no_prime_in_gap (start:=3216584) (ds:=[2,3,2,11,2,173,2,3,2,29,2,5,2,3,2,73,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
