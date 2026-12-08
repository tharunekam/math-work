import AdjacentEightKernel
import Adj3200001X3202000P034
import Adj3200001X3202000P035

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3200597 : List Entry := [⟨2,7,4,10243821156389⟩,⟨3,14,3,10243821156031⟩,⟨11,10,6,10243821156301⟩,⟨27,6,8,10243821155987⟩,⟨2,8,13,10243821102101⟩,⟨3,18,11,10243821145907⟩,⟨11,2,9,10243821155263⟩,⟨27,15,10,10243821152801⟩]
private theorem at3200597 : Packed 3200597 :=
  packed_of_table table3200597 (by decide +kernel) ⟨p10243821156389,p10243821156031,p10243821156301,p10243821155987,p10243821102101,p10243821145907,p10243821155263,p10243821152801,True.intro⟩ (by decide +kernel)

theorem span3200597 {m : ℕ} (lo : 3200597 ≤ m) (hi : m < 3200599) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200597
  · simpa only [same] using at3200597
  · exact False.elim (no_prime_in_gap (start:=3200598) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3200599 : List Entry := [⟨2,8,7,10243833958613⟩,⟨3,3,10,10243833955777⟩,⟨11,12,5,10243833958643⟩,⟨27,2,6,10243833958763⟩,⟨2,22,4,10243833941083⟩,⟨3,21,13,10243833893569⟩,⟨11,10,9,10243833957601⟩,⟨27,14,3,10243833958447⟩]
private theorem at3200599 : Packed 3200599 :=
  packed_of_table table3200599 (by decide +kernel) ⟨p10243833958613,p10243833955777,p10243833958643,p10243833958763,p10243833941083,p10243833893569,p10243833957601,p10243833958447,True.intro⟩ (by decide +kernel)

theorem span3200599 {m : ℕ} (lo : 3200599 ≤ m) (hi : m < 3200621) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200599
  · simpa only [same] using at3200599
  · exact False.elim (no_prime_in_gap (start:=3200600) (ds:=[2,3,2,7,2,5,2,3,2,61,2,23,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200621 : List Entry := [⟨2,10,10,10243974782563⟩,⟨3,12,8,10243974785059⟩,⟨11,15,7,10243974784873⟩,⟨27,9,5,10243974785609⟩,⟨2,20,11,10243974770957⟩,⟨3,17,9,10243974782891⟩,⟨11,18,2,10243974783067⟩,⟨27,5,6,10243974785599⟩]
private theorem at3200621 : Packed 3200621 :=
  packed_of_table table3200621 (by decide +kernel) ⟨p10243974782563,p10243974785059,p10243974784873,p10243974785609,p10243974770957,p10243974782891,p10243974783067,p10243974785599,True.intro⟩ (by decide +kernel)

theorem span3200621 {m : ℕ} (lo : 3200621 ≤ m) (hi : m < 3200629) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200621
  · simpa only [same] using at3200621
  · exact False.elim (no_prime_in_gap (start:=3200622) (ds:=[2,181,2,3,2,1559,2]) (by decide +kernel) (by omega) hi prime)

private def table3200629 : List Entry := [⟨2,8,5,10244025995597⟩,⟨3,13,3,10244025995407⟩,⟨11,12,7,10244025995339⟩,⟨27,9,10,10244025992609⟩,⟨2,11,8,10244025995113⟩,⟨3,5,9,10244025994483⟩,⟨11,15,14,10244025852913⟩,⟨27,21,13,10244025930433⟩]
private theorem at3200629 : Packed 3200629 :=
  packed_of_table table3200629 (by decide +kernel) ⟨p10244025995597,p10244025995407,p10244025995339,p10244025992609,p10244025995113,p10244025994483,p10244025852913,p10244025930433,True.intro⟩ (by decide +kernel)

theorem span3200629 {m : ℕ} (lo : 3200629 ≤ m) (hi : m < 3200663) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200629
  · simpa only [same] using at3200629
  · exact False.elim (no_prime_in_gap (start:=3200630) (ds:=[2,3,2,1579,2,5,2,3,2,13,2,17,2,3,2,5,2,823,2,3,2,353,2,47,2,3,2,23,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200663 : List Entry := [⟨2,5,4,10244243639557⟩,⟨3,2,6,10244243639507⟩,⟨11,9,5,10244243639521⟩,⟨27,11,3,10244243639503⟩,⟨2,14,8,10244243638753⟩,⟨3,15,2,10244243638961⟩,⟨11,7,9,10244243638411⟩,⟨27,21,11,10244243620729⟩]
private theorem at3200663 : Packed 3200663 :=
  packed_of_table table3200663 (by decide +kernel) ⟨p10244243639557,p10244243639507,p10244243639521,p10244243639503,p10244243638753,p10244243638961,p10244243638411,p10244243620729,True.intro⟩ (by decide +kernel)

theorem span3200663 {m : ℕ} (lo : 3200663 ≤ m) (hi : m < 3200671) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200663
  · simpa only [same] using at3200663
  · exact False.elim (no_prime_in_gap (start:=3200664) (ds:=[2,5,2,3,2,149,2]) (by decide +kernel) (by omega) hi prime)

private def table3200671 : List Entry := [⟨2,4,2,10244294850239⟩,⟨3,6,7,10244294850067⟩,⟨11,10,6,10244294850133⟩,⟨27,2,9,10244294849111⟩,⟨2,13,4,10244294850001⟩,⟨3,15,10,10244294846609⟩,⟨11,23,3,10244294821591⟩,⟨27,18,11,10244294839763⟩]
private theorem at3200671 : Packed 3200671 :=
  packed_of_table table3200671 (by decide +kernel) ⟨p10244294850239,p10244294850067,p10244294850133,p10244294849111,p10244294850001,p10244294846609,p10244294821591,p10244294839763,True.intro⟩ (by decide +kernel)

theorem span3200671 {m : ℕ} (lo : 3200671 ≤ m) (hi : m < 3200677) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200671
  · simpa only [same] using at3200671
  · exact False.elim (no_prime_in_gap (start:=3200672) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200677 : List Entry := [⟨2,17,8,10244333256293⟩,⟨3,5,3,10244333258323⟩,⟨11,16,9,10244333256197⟩,⟨27,18,2,10244333255771⟩,⟨2,20,5,10244333251541⟩,⟨3,10,6,10244333258213⟩,⟨11,15,11,10244333249809⟩,⟨27,6,10,10244333255323⟩]
private theorem at3200677 : Packed 3200677 :=
  packed_of_table table3200677 (by decide +kernel) ⟨p10244333256293,p10244333258323,p10244333256197,p10244333255771,p10244333251541,p10244333258213,p10244333249809,p10244333255323,True.intro⟩ (by decide +kernel)

theorem span3200677 {m : ℕ} (lo : 3200677 ≤ m) (hi : m < 3200689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200677
  · simpa only [same] using at3200677
  · exact False.elim (no_prime_in_gap (start:=3200678) (ds:=[2,3,2,11,2,19,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3200689 : List Entry := [⟨2,10,2,10244410074667⟩,⟨3,2,6,10244410074659⟩,⟨11,16,3,10244410073741⟩,⟨27,15,7,10244410073969⟩,⟨2,5,8,10244410074277⟩,⟨3,11,9,10244410073479⟩,⟨11,18,5,10244410072123⟩,⟨27,21,11,10244410055881⟩]
private theorem at3200689 : Packed 3200689 :=
  packed_of_table table3200689 (by decide +kernel) ⟨p10244410074667,p10244410074659,p10244410073741,p10244410073969,p10244410074277,p10244410073479,p10244410072123,p10244410055881,True.intro⟩ (by decide +kernel)

theorem span3200689 {m : ℕ} (lo : 3200689 ≤ m) (hi : m < 3200737) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200689
  · simpa only [same] using at3200689
  · exact False.elim (no_prime_in_gap (start:=3200690) (ds:=[2,3,2,1063,2,5,2,3,2,179,2,7,2,3,2,5,2,89,2,3,2,607,2,373,2,3,2,13,2,31,2,3,2,53,2,5,2,3,2,7,2,61,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200737 : List Entry := [⟨2,2,7,10244717343001⟩,⟨3,6,5,10244717343139⟩,⟨11,20,6,10244717336351⟩,⟨27,3,8,10244717342753⟩,⟨2,19,4,10244717338981⟩,⟨3,14,3,10244717342791⟩,⟨11,5,12,10244717322439⟩,⟨27,11,9,10244717341951⟩]
private theorem at3200737 : Packed 3200737 :=
  packed_of_table table3200737 (by decide +kernel) ⟨p10244717343001,p10244717343139,p10244717336351,p10244717342753,p10244717338981,p10244717342791,p10244717322439,p10244717341951,True.intro⟩ (by decide +kernel)

theorem span3200737 {m : ℕ} (lo : 3200737 ≤ m) (hi : m < 3200767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200737
  · simpa only [same] using at3200737
  · exact False.elim (no_prime_in_gap (start:=3200738) (ds:=[2,3,2,419,2,7,2,3,2,11,2,23,2,3,2,139,2,5,2,3,2,19,2,1427,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200767 : List Entry := [⟨2,10,4,10244909388227⟩,⟨3,11,3,10244909388199⟩,⟨11,3,8,10244909387857⟩,⟨27,7,6,10244909388239⟩,⟨2,4,11,10244909380367⟩,⟨3,6,10,10244909385259⟩,⟨11,15,7,10244909387521⟩,⟨27,2,9,10244909387159⟩]
private theorem at3200767 : Packed 3200767 :=
  packed_of_table table3200767 (by decide +kernel) ⟨p10244909388227,p10244909388199,p10244909387857,p10244909388239,p10244909380367,p10244909385259,p10244909387521,p10244909387159,True.intro⟩ (by decide +kernel)

theorem span3200767 {m : ℕ} (lo : 3200767 ≤ m) (hi : m < 3200773) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200767
  · simpa only [same] using at3200767
  · exact False.elim (no_prime_in_gap (start:=3200768) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
