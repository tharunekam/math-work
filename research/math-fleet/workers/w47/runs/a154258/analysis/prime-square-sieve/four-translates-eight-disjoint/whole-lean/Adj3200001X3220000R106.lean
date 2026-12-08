import AdjacentEightKernel
import Adj3200001X3220000P292
import Adj3200001X3220000P293

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215543 : List Entry := [⟨2,4,7,10339716784679⟩,⟨3,6,5,10339716784819⟩,⟨11,17,6,10339716783199⟩,⟨27,3,11,10339716776953⟩,⟨2,16,2,10339716783863⟩,⟨3,11,3,10339716784759⟩,⟨11,2,12,10339716764123⟩,⟨27,22,9,10339716766009⟩]
private theorem at3215543 : Packed 3215543 :=
  packed_of_table table3215543 (by decide +kernel) ⟨p10339716784679,p10339716784819,p10339716783199,p10339716776953,p10339716783863,p10339716784759,p10339716764123,p10339716766009,True.intro⟩ (by decide +kernel)

theorem span3215543 {m : ℕ} (lo : 3215543 ≤ m) (hi : m < 3215587) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215543
  · simpa only [same] using at3215543
  · exact False.elim (no_prime_in_gap (start:=3215544) (ds:=[2,5,2,3,2,29,2,173,2,3,2,5,2,103,2,3,2,23,2,13,2,3,2,17,2,7,2,3,2,193,2,5,2,3,2,19,2,919,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215587 : List Entry := [⟨2,7,7,10339999754389⟩,⟨3,3,4,10339999754561⟩,⟨11,15,8,10339999753529⟩,⟨27,6,5,10339999754563⟩,⟨2,17,10,10339999749949⟩,⟨3,10,6,10339999754453⟩,⟨11,16,9,10339999752437⟩,⟨27,19,3,10339999750411⟩]
private theorem at3215587 : Packed 3215587 :=
  packed_of_table table3215587 (by decide +kernel) ⟨p10339999754389,p10339999754561,p10339999753529,p10339999754563,p10339999749949,p10339999754453,p10339999752437,p10339999750411,True.intro⟩ (by decide +kernel)

theorem span3215587 {m : ℕ} (lo : 3215587 ≤ m) (hi : m < 3215591) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215587
  · simpa only [same] using at3215587
  · exact False.elim (no_prime_in_gap (start:=3215588) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215591 : List Entry := [⟨2,8,5,10340025479237⟩,⟨3,9,7,10340025479081⟩,⟨11,17,6,10340025477631⟩,⟨27,12,8,10340025478723⟩,⟨2,10,10,10340025476203⟩,⟨3,14,3,10340025478903⟩,⟨11,18,2,10340025476707⟩,⟨27,6,11,10340025471379⟩]
private theorem at3215591 : Packed 3215591 :=
  packed_of_table table3215591 (by decide +kernel) ⟨p10340025479237,p10340025479081,p10340025477631,p10340025478723,p10340025476203,p10340025478903,p10340025476707,p10340025471379,True.intro⟩ (by decide +kernel)

theorem span3215591 {m : ℕ} (lo : 3215591 ≤ m) (hi : m < 3215593) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215591
  · simpa only [same] using at3215591
  · exact False.elim (no_prime_in_gap (start:=3215592) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215593 : List Entry := [⟨2,2,4,10340038341641⟩,⟨3,9,2,10340038341617⟩,⟨11,16,3,10340038340669⟩,⟨27,6,11,10340038333747⟩,⟨2,26,8,10340038219817⟩,⟨3,3,7,10340038341481⟩,⟨11,7,9,10340038340491⟩,⟨27,25,6,10340038266587⟩]
private theorem at3215593 : Packed 3215593 :=
  packed_of_table table3215593 (by decide +kernel) ⟨p10340038341641,p10340038341617,p10340038340669,p10340038333747,p10340038219817,p10340038341481,p10340038340491,p10340038266587,True.intro⟩ (by decide +kernel)

theorem span3215593 {m : ℕ} (lo : 3215593 ≤ m) (hi : m < 3215603) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215593
  · simpa only [same] using at3215593
  · exact False.elim (no_prime_in_gap (start:=3215594) (ds:=[2,3,2,7,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215603 : List Entry := [⟨2,7,7,10340102653429⟩,⟨3,11,6,10340102653459⟩,⟨11,6,8,10340102653171⟩,⟨27,12,4,10340102653483⟩,⟨2,17,10,10340102648989⟩,⟨3,18,5,10340102651003⟩,⟨11,15,2,10340102653009⟩,⟨27,2,9,10340102652479⟩]
private theorem at3215603 : Packed 3215603 :=
  packed_of_table table3215603 (by decide +kernel) ⟨p10340102653429,p10340102653459,p10340102653171,p10340102653483,p10340102648989,p10340102651003,p10340102653009,p10340102652479,True.intro⟩ (by decide +kernel)

theorem span3215603 {m : ℕ} (lo : 3215603 ≤ m) (hi : m < 3215623) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215603
  · simpa only [same] using at3215603
  · exact False.elim (no_prime_in_gap (start:=3215604) (ds:=[2,5,2,3,2,109,2,7,2,3,2,5,2,19,2,3,2,577,2]) (by decide +kernel) (by omega) hi prime)

private def table3215623 : List Entry := [⟨2,7,4,10340231278109⟩,⟨3,5,3,10340231278123⟩,⟨11,9,5,10340231278081⟩,⟨27,6,8,10340231277707⟩,⟨2,17,11,10340231268613⟩,⟨3,15,2,10340231277521⟩,⟨11,4,6,10340231278073⟩,⟨27,11,9,10340231276911⟩]
private theorem at3215623 : Packed 3215623 :=
  packed_of_table table3215623 (by decide +kernel) ⟨p10340231278109,p10340231278123,p10340231278081,p10340231277707,p10340231268613,p10340231277521,p10340231278073,p10340231276911,True.intro⟩ (by decide +kernel)

theorem span3215623 {m : ℕ} (lo : 3215623 ≤ m) (hi : m < 3215629) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215623
  · simpa only [same] using at3215623
  · exact False.elim (no_prime_in_gap (start:=3215624) (ds:=[2,3,2,1741,2]) (by decide +kernel) (by omega) hi prime)

private def table3215629 : List Entry := [⟨2,10,8,10340269865147⟩,⟨3,13,3,10340269865407⟩,⟨11,12,2,10340269865507⟩,⟨27,2,9,10340269864511⟩,⟨2,17,4,10340269864037⟩,⟨3,9,11,10340269857689⟩,⟨11,16,6,10340269864601⟩,⟨27,15,10,10340269862033⟩]
private theorem at3215629 : Packed 3215629 :=
  packed_of_table table3215629 (by decide +kernel) ⟨p10340269865147,p10340269865407,p10340269865507,p10340269864511,p10340269864037,p10340269857689,p10340269864601,p10340269862033,True.intro⟩ (by decide +kernel)

theorem span3215629 {m : ℕ} (lo : 3215629 ≤ m) (hi : m < 3215651) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215629
  · simpa only [same] using at3215629
  · exact False.elim (no_prime_in_gap (start:=3215630) (ds:=[2,3,2,37,2,5,2,3,2,7,2,11,2,3,2,5,2,97,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215651 : List Entry := [⟨2,2,5,10340411353777⟩,⟨3,11,6,10340411353651⟩,⟨11,9,7,10340411353609⟩,⟨27,6,8,10340411353379⟩,⟨2,20,2,10340411347037⟩,⟨3,14,3,10340411353423⟩,⟨11,18,4,10340411351219⟩,⟨27,7,9,10340411352659⟩]
private theorem at3215651 : Packed 3215651 :=
  packed_of_table table3215651 (by decide +kernel) ⟨p10340411353777,p10340411353651,p10340411353609,p10340411353379,p10340411347037,p10340411353423,p10340411351219,p10340411352659,True.intro⟩ (by decide +kernel)

theorem span3215651 {m : ℕ} (lo : 3215651 ≤ m) (hi : m < 3215687) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215651
  · simpa only [same] using at3215651
  · exact False.elim (no_prime_in_gap (start:=3215652) (ds:=[2,7,2,3,2,131,2,89,2,3,2,11,2,5,2,3,2,17,2,41,2,3,2,5,2,59,2,3,2,7,2,1009,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215687 : List Entry := [⟨2,11,4,10340642881873⟩,⟨3,10,6,10340642881853⟩,⟨11,3,8,10340642881537⟩,⟨27,6,10,10340642878963⟩,⟨2,2,7,10340642881801⟩,⟨3,14,9,10340642880439⟩,⟨11,5,12,10340642861239⟩,⟨27,21,2,10340642871049⟩]
private theorem at3215687 : Packed 3215687 :=
  packed_of_table table3215687 (by decide +kernel) ⟨p10340642881873,p10340642881853,p10340642881537,p10340642878963,p10340642881801,p10340642880439,p10340642861239,p10340642871049,True.intro⟩ (by decide +kernel)

theorem span3215687 {m : ℕ} (lo : 3215687 ≤ m) (hi : m < 3215711) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215687
  · simpa only [same] using at3215687
  · exact False.elim (no_prime_in_gap (start:=3215688) (ds:=[2,1031,2,3,2,13,2,5,2,3,2,23,2,263,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215711 : List Entry := [⟨2,16,7,10340797234367⟩,⟨3,3,4,10340797235513⟩,⟨11,9,5,10340797235473⟩,⟨27,7,6,10340797235471⟩,⟨2,10,10,10340797232443⟩,⟨3,14,3,10340797235143⟩,⟨11,17,12,10340797213199⟩,⟨27,11,9,10340797234303⟩]
private theorem at3215711 : Packed 3215711 :=
  packed_of_table table3215711 (by decide +kernel) ⟨p10340797234367,p10340797235513,p10340797235473,p10340797235471,p10340797232443,p10340797235143,p10340797213199,p10340797234303,True.intro⟩ (by decide +kernel)

theorem span3215711 {m : ℕ} (lo : 3215711 ≤ m) (hi : m < 3215713) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215711
  · simpa only [same] using at3215711
  · exact False.elim (no_prime_in_gap (start:=3215712) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
