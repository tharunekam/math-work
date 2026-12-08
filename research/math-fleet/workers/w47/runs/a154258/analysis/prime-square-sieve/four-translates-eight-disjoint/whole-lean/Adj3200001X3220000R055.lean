import AdjacentEightKernel
import Adj3200001X3220000P250

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207943 : List Entry := [⟨2,16,2,10290898290263⟩,⟨3,5,9,10290898290091⟩,⟨11,9,7,10290898291057⟩,⟨27,7,6,10290898291199⟩,⟨2,22,8,10290898273099⟩,⟨3,13,12,10290898270283⟩,⟨11,15,11,10290898282729⟩,⟨27,3,10,10290898288249⟩]
private theorem at3207943 : Packed 3207943 :=
  packed_of_table table3207943 (by decide +kernel) ⟨p10290898290263,p10290898290091,p10290898291057,p10290898291199,p10290898273099,p10290898270283,p10290898282729,p10290898288249,True.intro⟩ (by decide +kernel)

theorem span3207943 {m : ℕ} (lo : 3207943 ≤ m) (hi : m < 3207949) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207943
  · simpa only [same] using at3207943
  · exact False.elim (no_prime_in_gap (start:=3207944) (ds:=[2,3,2,367,2]) (by decide +kernel) (by omega) hi prime)

private def table3207949 : List Entry := [⟨2,10,5,10290936786523⟩,⟨3,2,9,10290936785447⟩,⟨11,15,8,10290936785561⟩,⟨27,3,10,10290936783601⟩,⟨2,14,4,10290936786217⟩,⟨3,19,6,10290936782359⟩,⟨11,20,3,10290936779843⟩,⟨27,9,11,10290936778673⟩]
private theorem at3207949 : Packed 3207949 :=
  packed_of_table table3207949 (by decide +kernel) ⟨p10290936786523,p10290936785447,p10290936785561,p10290936783601,p10290936786217,p10290936782359,p10290936779843,p10290936778673,True.intro⟩ (by decide +kernel)

theorem span3207949 {m : ℕ} (lo : 3207949 ≤ m) (hi : m < 3207961) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207949
  · simpa only [same] using at3207949
  · exact False.elim (no_prime_in_gap (start:=3207950) (ds:=[2,3,2,7,2,5,2,3,2,1621,2]) (by decide +kernel) (by omega) hi prime)

private def table3207961 : List Entry := [⟨2,13,4,10291013777281⟩,⟨3,11,3,10291013777431⟩,⟨11,15,2,10291013776921⟩,⟨27,12,8,10291013776963⟩,⟨2,20,5,10291013770733⟩,⟨3,21,7,10291013766409⟩,⟨11,10,12,10291013756741⟩,⟨27,9,11,10291013769593⟩]
private theorem at3207961 : Packed 3207961 :=
  packed_of_table table3207961 (by decide +kernel) ⟨p10291013777281,p10291013777431,p10291013776921,p10291013776963,p10291013770733,p10291013766409,p10291013756741,p10291013769593,True.intro⟩ (by decide +kernel)

theorem span3207961 {m : ℕ} (lo : 3207961 ≤ m) (hi : m < 3207983) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207961
  · simpa only [same] using at3207961
  · exact False.elim (no_prime_in_gap (start:=3207962) (ds:=[2,3,2,5,2,7,2,3,2,13,2,31,2,3,2,1193,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207983 : List Entry := [⟨2,4,2,10291154928287⟩,⟨3,3,8,10291154927849⟩,⟨11,2,9,10291154927143⟩,⟨27,11,6,10291154928163⟩,⟨2,16,5,10291154927279⟩,⟨3,9,13,10291154873969⟩,⟨11,12,14,10291154786027⟩,⟨27,14,12,10291154907203⟩]
private theorem at3207983 : Packed 3207983 :=
  packed_of_table table3207983 (by decide +kernel) ⟨p10291154928287,p10291154927849,p10291154927143,p10291154928163,p10291154927279,p10291154873969,p10291154786027,p10291154907203,True.intro⟩ (by decide +kernel)

theorem span3207983 {m : ℕ} (lo : 3207983 ≤ m) (hi : m < 3207989) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207983
  · simpa only [same] using at3207983
  · exact False.elim (no_prime_in_gap (start:=3207984) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207989 : List Entry := [⟨2,8,5,10291193424077⟩,⟨3,13,3,10291193423887⟩,⟨11,9,8,10291193423657⟩,⟨27,11,9,10291193422903⟩,⟨2,10,10,10291193421043⟩,⟨3,18,11,10291193413619⟩,⟨11,16,6,10291193423081⟩,⟨27,19,15,10291193047867⟩]
private theorem at3207989 : Packed 3207989 :=
  packed_of_table table3207989 (by decide +kernel) ⟨p10291193424077,p10291193423887,p10291193423657,p10291193422903,p10291193421043,p10291193413619,p10291193423081,p10291193047867,True.intro⟩ (by decide +kernel)

theorem span3207989 {m : ℕ} (lo : 3207989 ≤ m) (hi : m < 3207991) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207989
  · simpa only [same] using at3207989
  · exact False.elim (no_prime_in_gap (start:=3207990) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207991 : List Entry := [⟨2,20,5,10291206249293⟩,⟨3,6,7,10291206255907⟩,⟨11,15,8,10291206255041⟩,⟨27,2,6,10291206256043⟩,⟨2,10,13,10291206201739⟩,⟨3,21,10,10291206242113⟩,⟨11,14,12,10291206234979⟩,⟨27,5,9,10291206254947⟩]
private theorem at3207991 : Packed 3207991 :=
  packed_of_table table3207991 (by decide +kernel) ⟨p10291206249293,p10291206255907,p10291206255041,p10291206256043,p10291206201739,p10291206242113,p10291206234979,p10291206254947,True.intro⟩ (by decide +kernel)

theorem span3207991 {m : ℕ} (lo : 3207991 ≤ m) (hi : m < 3208001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207991
  · simpa only [same] using at3207991
  · exact False.elim (no_prime_in_gap (start:=3207992) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208001 : List Entry := [⟨2,5,4,10291270415989⟩,⟨3,11,6,10291270415851⟩,⟨11,24,5,10291270369619⟩,⟨27,6,8,10291270415579⟩,⟨2,20,11,10291270401317⟩,⟨3,16,12,10291270394281⟩,⟨11,9,13,10291270361689⟩,⟨27,15,10,10291270412393⟩]
private theorem at3208001 : Packed 3208001 :=
  packed_of_table table3208001 (by decide +kernel) ⟨p10291270415989,p10291270415851,p10291270369619,p10291270415579,p10291270401317,p10291270394281,p10291270361689,p10291270412393,True.intro⟩ (by decide +kernel)

theorem span3208001 {m : ℕ} (lo : 3208001 ≤ m) (hi : m < 3208013) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208001
  · simpa only [same] using at3208001
  · exact False.elim (no_prime_in_gap (start:=3208002) (ds:=[2,163,2,3,2,11,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208013 : List Entry := [⟨2,2,4,10291347408161⟩,⟨3,5,3,10291347408163⟩,⟨11,4,9,10291347407021⟩,⟨27,6,7,10291347408019⟩,⟨2,16,10,10291347404159⟩,⟨3,12,8,10291347407587⟩,⟨11,14,12,10291347387067⟩,⟨27,13,6,10291347407899⟩]
private theorem at3208013 : Packed 3208013 :=
  packed_of_table table3208013 (by decide +kernel) ⟨p10291347408161,p10291347408163,p10291347407021,p10291347408019,p10291347404159,p10291347407587,p10291347387067,p10291347407899,True.intro⟩ (by decide +kernel)

theorem span3208013 {m : ℕ} (lo : 3208013 ≤ m) (hi : m < 3208021) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208013
  · simpa only [same] using at3208013
  · exact False.elim (no_prime_in_gap (start:=3208014) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3208021 : List Entry := [⟨2,8,7,10291398736253⟩,⟨3,6,4,10291398736427⟩,⟨11,9,2,10291398736417⟩,⟨27,7,6,10291398736391⟩,⟨2,2,10,10291398733417⟩,⟨3,15,5,10291398735809⟩,⟨11,17,9,10291398733699⟩,⟨27,18,11,10291398725963⟩]
private theorem at3208021 : Packed 3208021 :=
  packed_of_table table3208021 (by decide +kernel) ⟨p10291398736253,p10291398736427,p10291398736417,p10291398736391,p10291398733417,p10291398735809,p10291398733699,p10291398725963,True.intro⟩ (by decide +kernel)

theorem span3208021 {m : ℕ} (lo : 3208021 ≤ m) (hi : m < 3208039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208021
  · simpa only [same] using at3208021
  · exact False.elim (no_prime_in_gap (start:=3208022) (ds:=[2,3,2,5,2,67,2,3,2,251,2,83,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3208039 : List Entry := [⟨2,7,4,10291514225501⟩,⟨3,11,3,10291514225431⟩,⟨11,12,7,10291514225219⟩,⟨27,5,6,10291514225479⟩,⟨2,10,2,10291514225467⟩,⟨3,17,9,10291514222771⟩,⟨11,9,11,10291514217577⟩,⟨27,6,8,10291514225099⟩]
private theorem at3208039 : Packed 3208039 :=
  packed_of_table table3208039 (by decide +kernel) ⟨p10291514225501,p10291514225431,p10291514225219,p10291514225479,p10291514225467,p10291514222771,p10291514217577,p10291514225099,True.intro⟩ (by decide +kernel)

theorem span3208039 {m : ℕ} (lo : 3208039 ≤ m) (hi : m < 3208043) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208039
  · simpa only [same] using at3208039
  · exact False.elim (no_prime_in_gap (start:=3208040) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
