import AdjacentEightKernel
import Adj3200001X3220000P287
import Adj3200001X3220000P288

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214633 : List Entry := [⟨2,4,2,10333865324687⟩,⟨3,6,5,10333865324659⟩,⟨11,16,3,10333865323709⟩,⟨27,5,6,10333865324647⟩,⟨2,13,4,10333865324449⟩,⟨3,15,10,10333865321057⟩,⟨11,10,9,10333865323489⟩,⟨27,3,8,10333865324273⟩]
private theorem at3214633 : Packed 3214633 :=
  packed_of_table table3214633 (by decide +kernel) ⟨p10333865324687,p10333865324659,p10333865323709,p10333865324647,p10333865324449,p10333865321057,p10333865323489,p10333865324273,True.intro⟩ (by decide +kernel)

theorem span3214633 {m : ℕ} (lo : 3214633 ≤ m) (hi : m < 3214657) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214633
  · simpa only [same] using at3214633
  · exact False.elim (no_prime_in_gap (start:=3214634) (ds:=[2,3,2,43,2,61,2,3,2,337,2,5,2,3,2,17,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214657 : List Entry := [⟨2,13,8,10334019626977⟩,⟨3,14,3,10334019627271⟩,⟨11,7,6,10334019627583⟩,⟨27,6,5,10334019627643⟩,⟨2,19,4,10334019623461⟩,⟨3,11,9,10334019626407⟩,⟨11,9,10,10334019624601⟩,⟨27,18,7,10334019624923⟩]
private theorem at3214657 : Packed 3214657 :=
  packed_of_table table3214657 (by decide +kernel) ⟨p10334019626977,p10334019627271,p10334019627583,p10334019627643,p10334019623461,p10334019626407,p10334019624601,p10334019624923,True.intro⟩ (by decide +kernel)

theorem span3214657 {m : ℕ} (lo : 3214657 ≤ m) (hi : m < 3214663) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214657
  · simpa only [same] using at3214657
  · exact False.elim (no_prime_in_gap (start:=3214658) (ds:=[2,3,2,179,2]) (by decide +kernel) (by omega) hi prime)

private def table3214663 : List Entry := [⟨2,7,4,10334058203549⟩,⟨3,9,2,10334058203537⟩,⟨11,15,8,10334058202529⟩,⟨27,11,3,10334058203503⟩,⟨2,16,10,10334058199559⟩,⟨3,3,13,10334058149281⟩,⟨11,2,9,10334058202423⟩,⟨27,6,7,10334058203419⟩]
private theorem at3214663 : Packed 3214663 :=
  packed_of_table table3214663 (by decide +kernel) ⟨p10334058203549,p10334058203537,p10334058202529,p10334058203503,p10334058199559,p10334058149281,p10334058202423,p10334058203419,True.intro⟩ (by decide +kernel)

theorem span3214663 {m : ℕ} (lo : 3214663 ≤ m) (hi : m < 3214681) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214663
  · simpa only [same] using at3214663
  · exact False.elim (no_prime_in_gap (start:=3214664) (ds:=[2,3,2,19,2,31,2,3,2,7,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3214681 : List Entry := [⟨2,4,2,10334173931759⟩,⟨3,3,7,10334173931593⟩,⟨11,9,4,10334173931729⟩,⟨27,13,6,10334173931491⟩,⟨2,5,8,10334173931317⟩,⟨3,22,12,10334173893317⟩,⟨11,12,11,10334173923707⟩,⟨27,17,3,10334173930187⟩]
private theorem at3214681 : Packed 3214681 :=
  packed_of_table table3214681 (by decide +kernel) ⟨p10334173931759,p10334173931593,p10334173931729,p10334173931491,p10334173931317,p10334173893317,p10334173923707,p10334173930187,True.intro⟩ (by decide +kernel)

theorem span3214681 {m : ℕ} (lo : 3214681 ≤ m) (hi : m < 3214691) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214681
  · simpa only [same] using at3214681
  · exact False.elim (no_prime_in_gap (start:=3214682) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214691 : List Entry := [⟨2,5,4,10334238225469⟩,⟨3,19,12,10334238200567⟩,⟨11,17,3,10334238223891⟩,⟨27,7,9,10334238224339⟩,⟨2,10,10,10334238222403⟩,⟨3,3,13,10334238171193⟩,⟨11,18,5,10334238222883⟩,⟨27,15,11,10334238216977⟩]
private theorem at3214691 : Packed 3214691 :=
  packed_of_table table3214691 (by decide +kernel) ⟨p10334238225469,p10334238200567,p10334238223891,p10334238224339,p10334238222403,p10334238171193,p10334238222883,p10334238216977,True.intro⟩ (by decide +kernel)

theorem span3214691 {m : ℕ} (lo : 3214691 ≤ m) (hi : m < 3214693) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214691
  · simpa only [same] using at3214691
  · exact False.elim (no_prime_in_gap (start:=3214692) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214693 : List Entry := [⟨2,4,2,10334251084247⟩,⟨3,11,3,10334251084159⟩,⟨11,15,8,10334251083209⟩,⟨27,9,11,10334251076321⟩,⟨2,8,13,10334251029941⟩,⟨3,21,4,10334251073297⟩,⟨11,20,6,10334251077431⟩,⟨27,19,12,10334251059359⟩]
private theorem at3214693 : Packed 3214693 :=
  packed_of_table table3214693 (by decide +kernel) ⟨p10334251084247,p10334251084159,p10334251083209,p10334251076321,p10334251029941,p10334251073297,p10334251077431,p10334251059359,True.intro⟩ (by decide +kernel)

theorem span3214693 {m : ℕ} (lo : 3214693 ≤ m) (hi : m < 3214703) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214693
  · simpa only [same] using at3214693
  · exact False.elim (no_prime_in_gap (start:=3214694) (ds:=[2,3,2,317,2,241,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214703 : List Entry := [⟨2,5,4,10334315378197⟩,⟨3,3,7,10334315378041⟩,⟨11,9,10,10334315375161⟩,⟨27,15,5,10334315377601⟩,⟨2,16,2,10334315377223⟩,⟨3,14,3,10334315377831⟩,⟨11,17,12,10334315355887⟩,⟨27,18,11,10334315367731⟩]
private theorem at3214703 : Packed 3214703 :=
  packed_of_table table3214703 (by decide +kernel) ⟨p10334315378197,p10334315378041,p10334315375161,p10334315377601,p10334315377223,p10334315377831,p10334315355887,p10334315367731,True.intro⟩ (by decide +kernel)

theorem span3214703 {m : ℕ} (lo : 3214703 ≤ m) (hi : m < 3214711) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214703
  · simpa only [same] using at3214703
  · exact False.elim (no_prime_in_gap (start:=3214704) (ds:=[2,5,2,3,2,1613,2]) (by decide +kernel) (by omega) hi prime)

private def table3214711 : List Entry := [⟨2,2,11,10334366805601⟩,⟨3,6,7,10334366813347⟩,⟨11,9,5,10334366813473⟩,⟨27,5,6,10334366813479⟩,⟨2,10,13,10334366759179⟩,⟨3,14,9,10334366811991⟩,⟨11,15,2,10334366812921⟩,⟨27,12,8,10334366812963⟩]
private theorem at3214711 : Packed 3214711 :=
  packed_of_table table3214711 (by decide +kernel) ⟨p10334366805601,p10334366813347,p10334366813473,p10334366813479,p10334366759179,p10334366811991,p10334366812921,p10334366812963,True.intro⟩ (by decide +kernel)

theorem span3214711 {m : ℕ} (lo : 3214711 ≤ m) (hi : m < 3214759) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214711
  · simpa only [same] using at3214711
  · exact False.elim (no_prime_in_gap (start:=3214712) (ds:=[2,3,2,5,2,11,2,3,2,191,2,43,2,3,2,67,2,7,2,3,2,23,2,5,2,3,2,11,2,181,2,3,2,5,2,79,2,3,2,17,2,47,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214759 : List Entry := [⟨2,14,4,10334675427697⟩,⟨3,11,3,10334675427991⟩,⟨11,3,8,10334675427649⟩,⟨27,7,9,10334675426939⟩,⟨2,16,10,10334675424071⟩,⟨3,6,7,10334675427907⟩,⟨11,15,5,10334675427457⟩,⟨27,21,2,10334675417161⟩]
private theorem at3214759 : Packed 3214759 :=
  packed_of_table table3214759 (by decide +kernel) ⟨p10334675427697,p10334675427991,p10334675427649,p10334675426939,p10334675424071,p10334675427907,p10334675427457,p10334675417161,True.intro⟩ (by decide +kernel)

theorem span3214759 {m : ℕ} (lo : 3214759 ≤ m) (hi : m < 3214763) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214759
  · simpa only [same] using at3214759
  · exact False.elim (no_prime_in_gap (start:=3214760) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214763 : List Entry := [⟨2,2,7,10334701146001⟩,⟨3,5,6,10334701146103⟩,⟨11,15,2,10334701145569⟩,⟨27,9,11,10334701138241⟩,⟨2,17,8,10334701144133⟩,⟨3,11,9,10334701144927⟩,⟨11,18,4,10334701143587⟩,⟨27,19,12,10334701121279⟩]
private theorem at3214763 : Packed 3214763 :=
  packed_of_table table3214763 (by decide +kernel) ⟨p10334701146001,p10334701146103,p10334701145569,p10334701138241,p10334701144133,p10334701144927,p10334701143587,p10334701121279,True.intro⟩ (by decide +kernel)

theorem span3214763 {m : ℕ} (lo : 3214763 ≤ m) (hi : m < 3214777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214763
  · simpa only [same] using at3214763
  · exact False.elim (no_prime_in_gap (start:=3214764) (ds:=[2,5,2,3,2,41,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
