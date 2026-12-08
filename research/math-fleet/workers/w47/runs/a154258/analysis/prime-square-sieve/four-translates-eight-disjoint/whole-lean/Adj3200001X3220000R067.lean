import AdjacentEightKernel
import Adj3200001X3220000P260

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209683 : List Entry := [⟨2,4,2,10302064960487⟩,⟨3,5,6,10302064960423⟩,⟨11,16,3,10302064959509⟩,⟨27,11,9,10302064959271⟩,⟨2,25,7,10302064885297⟩,⟨3,9,10,10302064957433⟩,⟨11,10,12,10302064939709⟩,⟨27,3,11,10302064952593⟩]
private theorem at3209683 : Packed 3209683 :=
  packed_of_table table3209683 (by decide +kernel) ⟨p10302064960487,p10302064960423,p10302064959509,p10302064959271,p10302064885297,p10302064957433,p10302064939709,p10302064952593,True.intro⟩ (by decide +kernel)

theorem span3209683 {m : ℕ} (lo : 3209683 ≤ m) (hi : m < 3209699) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209683
  · simpa only [same] using at3209683
  · exact False.elim (no_prime_in_gap (start:=3209684) (ds:=[2,3,2,13,2,7,2,3,2,83,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209699 : List Entry := [⟨2,7,4,10302167670581⟩,⟨3,11,6,10302167670451⟩,⟨11,9,7,10302167670409⟩,⟨27,19,3,10302167666443⟩,⟨2,2,8,10302167670161⟩,⟨3,18,2,10302167668019⟩,⟨11,24,5,10302167624219⟩,⟨27,21,10,10302167656657⟩]
private theorem at3209699 : Packed 3209699 :=
  packed_of_table table3209699 (by decide +kernel) ⟨p10302167670581,p10302167670451,p10302167670409,p10302167666443,p10302167670161,p10302167668019,p10302167624219,p10302167656657,True.intro⟩ (by decide +kernel)

theorem span3209699 {m : ℕ} (lo : 3209699 ≤ m) (hi : m < 3209741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209699
  · simpa only [same] using at3209699
  · exact False.elim (no_prime_in_gap (start:=3209700) (ds:=[2,11,2,3,2,5,2,331,2,3,2,1171,2,13,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,569,2,7,2,3,2,5,2,73,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209741 : List Entry := [⟨2,5,4,10302437287069⟩,⟨3,14,3,10302437286703⟩,⟨11,15,7,10302437286313⟩,⟨27,10,6,10302437286989⟩,⟨2,20,5,10302437280293⟩,⟨3,11,9,10302437285839⟩,⟨11,18,10,10302437281483⟩,⟨27,12,8,10302437286523⟩]
private theorem at3209741 : Packed 3209741 :=
  packed_of_table table3209741 (by decide +kernel) ⟨p10302437287069,p10302437286703,p10302437286313,p10302437286989,p10302437280293,p10302437285839,p10302437281483,p10302437286523,True.intro⟩ (by decide +kernel)

theorem span3209741 {m : ℕ} (lo : 3209741 ≤ m) (hi : m < 3209761) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209741
  · simpa only [same] using at3209741
  · exact False.elim (no_prime_in_gap (start:=3209742) (ds:=[2,1753,2,3,2,1129,2,29,2,3,2,17,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209761 : List Entry := [⟨2,4,11,10302565669199⟩,⟨3,11,6,10302565676971⟩,⟨11,9,8,10302565676657⟩,⟨27,15,2,10302565676537⟩,⟨2,23,10,10302565645441⟩,⟨3,19,3,10302565672939⟩,⟨11,18,5,10302565674523⟩,⟨27,7,9,10302565675979⟩]
private theorem at3209761 : Packed 3209761 :=
  packed_of_table table3209761 (by decide +kernel) ⟨p10302565669199,p10302565676971,p10302565676657,p10302565676537,p10302565645441,p10302565672939,p10302565674523,p10302565675979,True.intro⟩ (by decide +kernel)

theorem span3209761 {m : ℕ} (lo : 3209761 ≤ m) (hi : m < 3209797) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209761
  · simpa only [same] using at3209761
  · exact False.elim (no_prime_in_gap (start:=3209762) (ds:=[2,3,2,5,2,11,2,3,2,31,2,7,2,3,2,59,2,479,2,3,2,193,2,5,2,3,2,11,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209797 : List Entry := [⟨2,2,4,10302796781201⟩,⟨3,11,9,10302796779967⟩,⟨11,16,3,10302796780229⟩,⟨27,7,6,10302796781159⟩,⟨2,23,5,10302796752529⟩,⟨3,3,13,10302796726921⟩,⟨11,15,8,10302796780169⟩,⟨27,21,7,10302796770121⟩]
private theorem at3209797 : Packed 3209797 :=
  packed_of_table table3209797 (by decide +kernel) ⟨p10302796781201,p10302796779967,p10302796780229,p10302796781159,p10302796752529,p10302796726921,p10302796780169,p10302796770121,True.intro⟩ (by decide +kernel)

theorem span3209797 {m : ℕ} (lo : 3209797 ≤ m) (hi : m < 3209809) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209797
  · simpa only [same] using at3209797
  · exact False.elim (no_prime_in_gap (start:=3209798) (ds:=[2,3,2,7,2,19,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3209809 : List Entry := [⟨2,13,4,10302873816241⟩,⟨3,6,7,10302873816307⟩,⟨11,2,6,10302873816427⟩,⟨27,10,3,10302873816449⟩,⟨2,22,8,10302873798331⟩,⟨3,21,5,10302873805513⟩,⟨11,15,2,10302873815881⟩,⟨27,9,11,10302873808553⟩]
private theorem at3209809 : Packed 3209809 :=
  packed_of_table table3209809 (by decide +kernel) ⟨p10302873816241,p10302873816307,p10302873816427,p10302873816449,p10302873798331,p10302873805513,p10302873815881,p10302873808553,True.intro⟩ (by decide +kernel)

theorem span3209809 {m : ℕ} (lo : 3209809 ≤ m) (hi : m < 3209813) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209809
  · simpa only [same] using at3209809
  · exact False.elim (no_prime_in_gap (start:=3209810) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209813 : List Entry := [⟨2,10,5,10302899494891⟩,⟨3,3,7,10302899494801⟩,⟨11,4,6,10302899494913⟩,⟨27,19,3,10302899490811⟩,⟨2,2,8,10302899494529⟩,⟨3,5,9,10302899493811⟩,⟨11,13,12,10302899474011⟩,⟨27,21,2,10302899484049⟩]
private theorem at3209813 : Packed 3209813 :=
  packed_of_table table3209813 (by decide +kernel) ⟨p10302899494891,p10302899494801,p10302899494913,p10302899490811,p10302899494529,p10302899493811,p10302899474011,p10302899484049,True.intro⟩ (by decide +kernel)

theorem span3209813 {m : ℕ} (lo : 3209813 ≤ m) (hi : m < 3209837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209813
  · simpa only [same] using at3209813
  · exact False.elim (no_prime_in_gap (start:=3209814) (ds:=[2,5,2,3,2,359,2,17,2,3,2,5,2,97,2,3,2,311,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209837 : List Entry := [⟨2,5,4,10303053566557⟩,⟨3,9,7,10303053566369⟩,⟨11,7,6,10303053566503⟩,⟨27,14,12,10303053545483⟩,⟨2,8,2,10303053566549⟩,⟨3,18,5,10303053563963⟩,⟨11,3,8,10303053566137⟩,⟨27,21,13,10303053501361⟩]
private theorem at3209837 : Packed 3209837 :=
  packed_of_table table3209837 (by decide +kernel) ⟨p10303053566557,p10303053566369,p10303053566503,p10303053545483,p10303053566549,p10303053563963,p10303053566137,p10303053501361,True.intro⟩ (by decide +kernel)

theorem span3209837 {m : ℕ} (lo : 3209837 ≤ m) (hi : m < 3209867) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209837
  · simpa only [same] using at3209837
  · exact False.elim (no_prime_in_gap (start:=3209838) (ds:=[2,53,2,3,2,7,2,5,2,3,2,41,2,577,2,3,2,5,2,7,2,3,2,37,2,281,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209867 : List Entry := [⟨2,8,2,10303246157669⟩,⟨3,10,6,10303246157573⟩,⟨11,6,4,10303246157683⟩,⟨27,11,3,10303246157623⟩,⟨2,17,5,10303246156069⟩,⟨3,3,7,10303246157521⟩,⟨11,15,8,10303246156649⟩,⟨27,14,9,10303246156183⟩]
private theorem at3209867 : Packed 3209867 :=
  packed_of_table table3209867 (by decide +kernel) ⟨p10303246157669,p10303246157573,p10303246157683,p10303246157623,p10303246156069,p10303246157521,p10303246156649,p10303246156183,True.intro⟩ (by decide +kernel)

theorem span3209867 {m : ℕ} (lo : 3209867 ≤ m) (hi : m < 3209887) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209867
  · simpa only [same] using at3209867
  · exact False.elim (no_prime_in_gap (start:=3209868) (ds:=[2,13,2,3,2,907,2,5,2,3,2,19,2,61,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209887 : List Entry := [⟨2,10,4,10303374552707⟩,⟨3,15,10,10303374549137⟩,⟨11,21,8,10303374541393⟩,⟨27,11,9,10303374551551⟩,⟨2,16,2,10303374551783⟩,⟨3,3,11,10303374544849⟩,⟨11,23,3,10303374524119⟩,⟨27,18,5,10303374550187⟩]
private theorem at3209887 : Packed 3209887 :=
  packed_of_table table3209887 (by decide +kernel) ⟨p10303374552707,p10303374549137,p10303374541393,p10303374551551,p10303374551783,p10303374544849,p10303374524119,p10303374550187,True.intro⟩ (by decide +kernel)

theorem span3209887 {m : ℕ} (lo : 3209887 ≤ m) (hi : m < 3209891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209887
  · simpa only [same] using at3209887
  · exact False.elim (no_prime_in_gap (start:=3209888) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
