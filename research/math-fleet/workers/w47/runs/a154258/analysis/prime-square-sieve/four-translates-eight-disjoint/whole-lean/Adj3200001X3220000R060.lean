import AdjacentEightKernel
import Adj3200001X3220000P254
import Adj3200001X3220000P255

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208729 : List Entry := [⟨2,8,5,10295941795397⟩,⟨3,6,4,10295941795427⟩,⟨11,18,2,10295941792867⟩,⟨27,21,7,10295941784353⟩,⟨2,7,8,10295941794989⟩,⟨3,11,3,10295941795351⟩,⟨11,17,9,10295941792699⟩,⟨27,3,13,10295941741177⟩]
private theorem at3208729 : Packed 3208729 :=
  packed_of_table table3208729 (by decide +kernel) ⟨p10295941795397,p10295941795427,p10295941792867,p10295941784353,p10295941794989,p10295941795351,p10295941792699,p10295941741177,True.intro⟩ (by decide +kernel)

theorem span3208729 {m : ℕ} (lo : 3208729 ≤ m) (hi : m < 3208769) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208729
  · simpa only [same] using at3208729
  · exact False.elim (no_prime_in_gap (start:=3208730) (ds:=[2,3,2,11,2,5,2,3,2,19,2,1583,2,3,2,5,2,223,2,3,2,7,2,23,2,3,2,467,2,103,2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208769 : List Entry := [⟨2,2,10,10296198492337⟩,⟨3,12,4,10296198495211⟩,⟨11,16,3,10296198494381⟩,⟨27,13,6,10296198495091⟩,⟨2,25,2,10296198420337⟩,⟨3,9,7,10296198495161⟩,⟨11,18,5,10296198492763⟩,⟨27,5,9,10296198494227⟩]
private theorem at3208769 : Packed 3208769 :=
  packed_of_table table3208769 (by decide +kernel) ⟨p10296198492337,p10296198495211,p10296198494381,p10296198495091,p10296198420337,p10296198495161,p10296198492763,p10296198494227,True.intro⟩ (by decide +kernel)

theorem span3208769 {m : ℕ} (lo : 3208769 ≤ m) (hi : m < 3208771) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208769
  · simpa only [same] using at3208769
  · exact False.elim (no_prime_in_gap (start:=3208770) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208771 : List Entry := [⟨2,5,4,10296211330429⟩,⟨3,9,7,10296211330241⟩,⟨11,2,6,10296211330387⟩,⟨27,13,3,10296211330231⟩,⟨2,20,10,10296211320653⟩,⟨3,10,9,10296211329233⟩,⟨11,12,5,10296211330283⟩,⟨27,18,11,10296211319963⟩]
private theorem at3208771 : Packed 3208771 :=
  packed_of_table table3208771 (by decide +kernel) ⟨p10296211330429,p10296211330241,p10296211330387,p10296211330231,p10296211320653,p10296211329233,p10296211330283,p10296211319963,True.intro⟩ (by decide +kernel)

theorem span3208771 {m : ℕ} (lo : 3208771 ≤ m) (hi : m < 3208781) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208771
  · simpa only [same] using at3208771
  · exact False.elim (no_prime_in_gap (start:=3208772) (ds:=[2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208781 : List Entry := [⟨2,10,4,10296275505899⟩,⟨3,6,5,10296275505931⟩,⟨11,12,2,10296275505827⟩,⟨27,7,6,10296275505911⟩,⟨2,11,8,10296275505433⟩,⟨3,5,9,10296275504803⟩,⟨11,13,12,10296275485003⟩,⟨27,22,3,10296275488273⟩]
private theorem at3208781 : Packed 3208781 :=
  packed_of_table table3208781 (by decide +kernel) ⟨p10296275505899,p10296275505931,p10296275505827,p10296275505911,p10296275505433,p10296275504803,p10296275485003,p10296275488273,True.intro⟩ (by decide +kernel)

theorem span3208781 {m : ℕ} (lo : 3208781 ≤ m) (hi : m < 3208787) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208781
  · simpa only [same] using at3208781
  · exact False.elim (no_prime_in_gap (start:=3208782) (ds:=[2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208787 : List Entry := [⟨2,11,8,10296314010841⟩,⟨3,9,2,10296314011337⟩,⟨11,18,10,10296314005771⟩,⟨27,5,6,10296314011327⟩,⟨2,20,7,10296314004437⟩,⟨3,17,9,10296314008619⟩,⟨11,23,3,10296313982719⟩,⟨27,6,11,10296314003467⟩]
private theorem at3208787 : Packed 3208787 :=
  packed_of_table table3208787 (by decide +kernel) ⟨p10296314010841,p10296314011337,p10296314005771,p10296314011327,p10296314004437,p10296314008619,p10296313982719,p10296314003467,True.intro⟩ (by decide +kernel)

theorem span3208787 {m : ℕ} (lo : 3208787 ≤ m) (hi : m < 3208811) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208787
  · simpa only [same] using at3208787
  · exact False.elim (no_prime_in_gap (start:=3208788) (ds:=[2,43,2,3,2,7,2,5,2,3,2,11,2,17,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208811 : List Entry := [⟨2,7,7,10296468033541⟩,⟨3,13,3,10296468033487⟩,⟨11,15,4,10296468033113⟩,⟨27,14,6,10296468033307⟩,⟨2,25,2,10296467958697⟩,⟨3,6,14,10296467891587⟩,⟨11,18,5,10296468031123⟩,⟨27,10,9,10296468032537⟩]
private theorem at3208811 : Packed 3208811 :=
  packed_of_table table3208811 (by decide +kernel) ⟨p10296468033541,p10296468033487,p10296468033113,p10296468033307,p10296467958697,p10296467891587,p10296468031123,p10296468032537,True.intro⟩ (by decide +kernel)

theorem span3208811 {m : ℕ} (lo : 3208811 ≤ m) (hi : m < 3208813) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208811
  · simpa only [same] using at3208811
  · exact False.elim (no_prime_in_gap (start:=3208812) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208813 : List Entry := [⟨2,4,5,10296480868943⟩,⟨3,11,3,10296480868879⟩,⟨11,9,7,10296480868777⟩,⟨27,12,8,10296480868411⟩,⟨2,16,2,10296480867983⟩,⟨3,10,6,10296480868853⟩,⟨11,7,12,10296480848231⟩,⟨27,15,10,10296480865361⟩]
private theorem at3208813 : Packed 3208813 :=
  packed_of_table table3208813 (by decide +kernel) ⟨p10296480868943,p10296480868879,p10296480868777,p10296480868411,p10296480867983,p10296480868853,p10296480848231,p10296480865361,True.intro⟩ (by decide +kernel)

theorem span3208813 {m : ℕ} (lo : 3208813 ≤ m) (hi : m < 3208817) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208813
  · simpa only [same] using at3208813
  · exact False.elim (no_prime_in_gap (start:=3208814) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208817 : List Entry := [⟨2,4,5,10296506539463⟩,⟨3,5,3,10296506539483⟩,⟨11,10,6,10296506539381⟩,⟨27,6,7,10296506539339⟩,⟨2,13,8,10296506538817⟩,⟨3,15,10,10296506535857⟩,⟨11,26,12,10296506397371⟩,⟨27,2,9,10296506538359⟩]
private theorem at3208817 : Packed 3208817 :=
  packed_of_table table3208817 (by decide +kernel) ⟨p10296506539463,p10296506539483,p10296506539381,p10296506539339,p10296506538817,p10296506535857,p10296506397371,p10296506538359,True.intro⟩ (by decide +kernel)

theorem span3208817 {m : ℕ} (lo : 3208817 ≤ m) (hi : m < 3208819) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208817
  · simpa only [same] using at3208817
  · exact False.elim (no_prime_in_gap (start:=3208818) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208819 : List Entry := [⟨2,4,2,10296519374759⟩,⟨3,3,5,10296519374737⟩,⟨11,9,10,10296519371713⟩,⟨27,5,6,10296519374719⟩,⟨2,7,4,10296519374741⟩,⟨3,12,8,10296519374179⟩,⟨11,15,11,10296519366241⟩,⟨27,2,9,10296519373631⟩]
private theorem at3208819 : Packed 3208819 :=
  packed_of_table table3208819 (by decide +kernel) ⟨p10296519374759,p10296519374737,p10296519371713,p10296519374719,p10296519374741,p10296519374179,p10296519366241,p10296519373631,True.intro⟩ (by decide +kernel)

theorem span3208819 {m : ℕ} (lo : 3208819 ≤ m) (hi : m < 3208837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208819
  · simpa only [same] using at3208819
  · exact False.elim (no_prime_in_gap (start:=3208820) (ds:=[2,3,2,107,2,5,2,3,2,13,2,47,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208837 : List Entry := [⟨2,4,2,10296634892567⟩,⟨3,3,4,10296634892561⟩,⟨11,16,3,10296634891589⟩,⟨27,5,6,10296634892527⟩,⟨2,10,7,10296634892347⟩,⟨3,6,5,10296634892539⟩,⟨11,9,10,10296634889521⟩,⟨27,7,9,10296634891427⟩]
private theorem at3208837 : Packed 3208837 :=
  packed_of_table table3208837 (by decide +kernel) ⟨p10296634892567,p10296634892561,p10296634891589,p10296634892527,p10296634892347,p10296634892539,p10296634889521,p10296634891427,True.intro⟩ (by decide +kernel)

theorem span3208837 {m : ℕ} (lo : 3208837 ≤ m) (hi : m < 3208847) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208837
  · simpa only [same] using at3208837
  · exact False.elim (no_prime_in_gap (start:=3208838) (ds:=[2,3,2,31,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
