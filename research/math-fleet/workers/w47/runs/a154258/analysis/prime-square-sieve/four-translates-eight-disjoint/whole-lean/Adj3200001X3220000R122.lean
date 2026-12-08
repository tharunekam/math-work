import AdjacentEightKernel
import Adj3200001X3220000P305
import Adj3200001X3220000P306

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217813 : List Entry := [⟨2,5,4,10354320502957⟩,⟨3,10,6,10354320502853⟩,⟨11,7,3,10354320502963⟩,⟨27,14,9,10354320501463⟩,⟨2,17,2,10354320501373⟩,⟨3,15,10,10354320499337⟩,⟨11,9,5,10354320502921⟩,⟨27,18,7,10354320500243⟩]
private theorem at3217813 : Packed 3217813 :=
  packed_of_table table3217813 (by decide +kernel) ⟨p10354320502957,p10354320502853,p10354320502963,p10354320501463,p10354320501373,p10354320499337,p10354320502921,p10354320500243,True.intro⟩ (by decide +kernel)

theorem span3217813 {m : ℕ} (lo : 3217813 ≤ m) (hi : m < 3217817) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217813
  · simpa only [same] using at3217813
  · exact False.elim (no_prime_in_gap (start:=3217814) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217817 : List Entry := [⟨2,2,8,10354346245049⟩,⟨3,5,3,10354346245483⟩,⟨11,4,6,10354346245433⟩,⟨27,12,4,10354346245363⟩,⟨2,16,2,10354346244503⟩,⟨3,11,9,10354346244247⟩,⟨11,9,7,10354346245297⟩,⟨27,6,10,10354346242483⟩]
private theorem at3217817 : Packed 3217817 :=
  packed_of_table table3217817 (by decide +kernel) ⟨p10354346245049,p10354346245483,p10354346245433,p10354346245363,p10354346244503,p10354346244247,p10354346245297,p10354346242483,True.intro⟩ (by decide +kernel)

theorem span3217817 {m : ℕ} (lo : 3217817 ≤ m) (hi : m < 3217829) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217817
  · simpa only [same] using at3217817
  · exact False.elim (no_prime_in_gap (start:=3217818) (ds:=[2,11,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217829 : List Entry := [⟨2,10,2,10354423473187⟩,⟨3,11,3,10354423473151⟩,⟨11,9,7,10354423473049⟩,⟨27,17,6,10354423471607⟩,⟨2,16,10,10354423469231⟩,⟨3,18,11,10354423462739⟩,⟨11,15,8,10354423472201⟩,⟨27,6,13,10354423418971⟩]
private theorem at3217829 : Packed 3217829 :=
  packed_of_table table3217829 (by decide +kernel) ⟨p10354423473187,p10354423473151,p10354423473049,p10354423471607,p10354423469231,p10354423462739,p10354423472201,p10354423418971,True.intro⟩ (by decide +kernel)

theorem span3217829 {m : ℕ} (lo : 3217829 ≤ m) (hi : m < 3217843) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217829
  · simpa only [same] using at3217829
  · exact False.elim (no_prime_in_gap (start:=3217830) (ds:=[2,31,2,3,2,5,2,7,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3217843 : List Entry := [⟨2,17,8,10354513570613⟩,⟨3,15,5,10354513572017⟩,⟨11,23,3,10354513543999⟩,⟨27,13,9,10354513571287⟩,⟨2,7,10,10354513569613⟩,⟨3,18,11,10354513562147⟩,⟨11,4,15,10354513200557⟩,⟨27,14,12,10354513551563⟩]
private theorem at3217843 : Packed 3217843 :=
  packed_of_table table3217843 (by decide +kernel) ⟨p10354513570613,p10354513572017,p10354513543999,p10354513571287,p10354513569613,p10354513562147,p10354513200557,p10354513551563,True.intro⟩ (by decide +kernel)

theorem span3217843 {m : ℕ} (lo : 3217843 ≤ m) (hi : m < 3217847) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217843
  · simpa only [same] using at3217843
  · exact False.elim (no_prime_in_gap (start:=3217844) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217847 : List Entry := [⟨2,13,8,10354539314737⟩,⟨3,5,3,10354539315403⟩,⟨11,9,4,10354539315377⟩,⟨27,18,5,10354539312827⟩,⟨2,10,10,10354539312331⟩,⟨3,7,9,10354539314243⟩,⟨11,15,7,10354539314641⟩,⟨27,6,13,10354539261139⟩]
private theorem at3217847 : Packed 3217847 :=
  packed_of_table table3217847 (by decide +kernel) ⟨p10354539314737,p10354539315403,p10354539315377,p10354539312827,p10354539312331,p10354539314243,p10354539314641,p10354539261139,True.intro⟩ (by decide +kernel)

theorem span3217847 {m : ℕ} (lo : 3217847 ≤ m) (hi : m < 3217849) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217847
  · simpa only [same] using at3217847
  · exact False.elim (no_prime_in_gap (start:=3217848) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3217849 : List Entry := [⟨2,13,8,10354552186129⟩,⟨3,11,6,10354552186651⟩,⟨11,12,7,10354552186499⟩,⟨27,21,5,10354552175857⟩,⟨2,16,14,10354552043687⟩,⟨3,14,3,10354552186423⟩,⟨11,23,9,10354552156999⟩,⟨27,24,4,10354552140451⟩]
private theorem at3217849 : Packed 3217849 :=
  packed_of_table table3217849 (by decide +kernel) ⟨p10354552186129,p10354552186651,p10354552186499,p10354552175857,p10354552043687,p10354552186423,p10354552156999,p10354552140451,True.intro⟩ (by decide +kernel)

theorem span3217849 {m : ℕ} (lo : 3217849 ≤ m) (hi : m < 3217873) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217849
  · simpa only [same] using at3217849
  · exact False.elim (no_prime_in_gap (start:=3217850) (ds:=[2,3,2,37,2,5,2,3,2,19,2,23,2,3,2,5,2,317,2,3,2,373,2]) (by decide +kernel) (by omega) hi prime)

private def table3217873 : List Entry := [⟨2,7,4,10354706644109⟩,⟨3,3,7,10354706643961⟩,⟨11,8,9,10354706642963⟩,⟨27,11,6,10354706644003⟩,⟨2,16,2,10354706643143⟩,⟨3,6,8,10354706643683⟩,⟨11,18,10,10354706638531⟩,⟨27,15,5,10354706643521⟩]
private theorem at3217873 : Packed 3217873 :=
  packed_of_table table3217873 (by decide +kernel) ⟨p10354706644109,p10354706643961,p10354706642963,p10354706644003,p10354706643143,p10354706643683,p10354706638531,p10354706643521,True.intro⟩ (by decide +kernel)

theorem span3217873 {m : ℕ} (lo : 3217873 ≤ m) (hi : m < 3217891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217873
  · simpa only [same] using at3217873
  · exact False.elim (no_prime_in_gap (start:=3217874) (ds:=[2,3,2,13,2,7,2,3,2,179,2,5,2,3,2,193,2]) (by decide +kernel) (by omega) hi prime)

private def table3217891 : List Entry := [⟨2,8,5,10354822487837⟩,⟨3,2,6,10354822487819⟩,⟨11,12,2,10354822487747⟩,⟨27,15,7,10354822487129⟩,⟨2,16,10,10354822483871⟩,⟨3,11,9,10354822486639⟩,⟨11,4,15,10354822115789⟩,⟨27,20,12,10354822460407⟩]
private theorem at3217891 : Packed 3217891 :=
  packed_of_table table3217891 (by decide +kernel) ⟨p10354822487837,p10354822487819,p10354822487747,p10354822487129,p10354822483871,p10354822486639,p10354822115789,p10354822460407,True.intro⟩ (by decide +kernel)

theorem span3217891 {m : ℕ} (lo : 3217891 ≤ m) (hi : m < 3217931) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217891
  · simpa only [same] using at3217891
  · exact False.elim (no_prime_in_gap (start:=3217892) (ds:=[2,3,2,5,2,19,2,3,2,113,2,13,2,3,2,7,2,277,2,3,2,17,2,5,2,3,2,59,2,7,2,3,2,5,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217931 : List Entry := [⟨2,8,2,10355079920741⟩,⟨3,13,3,10355079920527⟩,⟨11,15,10,10355079917137⟩,⟨27,7,6,10355079920711⟩,⟨2,10,5,10355079920683⟩,⟨3,12,8,10355079920179⟩,⟨11,21,4,10355079909817⟩,⟨27,9,11,10355079912833⟩]
private theorem at3217931 : Packed 3217931 :=
  packed_of_table table3217931 (by decide +kernel) ⟨p10355079920741,p10355079920527,p10355079917137,p10355079920711,p10355079920683,p10355079920179,p10355079909817,p10355079912833,True.intro⟩ (by decide +kernel)

theorem span3217931 {m : ℕ} (lo : 3217931 ≤ m) (hi : m < 3217937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217931
  · simpa only [same] using at3217931
  · exact False.elim (no_prime_in_gap (start:=3217932) (ds:=[2,61,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217937 : List Entry := [⟨2,4,2,10355118535967⟩,⟨3,2,6,10355118535907⟩,⟨11,10,9,10355118534769⟩,⟨27,15,5,10355118535361⟩,⟨2,19,4,10355118531781⟩,⟨3,6,8,10355118535523⟩,⟨11,23,3,10355118507319⟩,⟨27,18,11,10355118525491⟩]
private theorem at3217937 : Packed 3217937 :=
  packed_of_table table3217937 (by decide +kernel) ⟨p10355118535967,p10355118535907,p10355118534769,p10355118535361,p10355118531781,p10355118535523,p10355118507319,p10355118525491,True.intro⟩ (by decide +kernel)

theorem span3217937 {m : ℕ} (lo : 3217937 ≤ m) (hi : m < 3217939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217937
  · simpa only [same] using at3217937
  · exact False.elim (no_prime_in_gap (start:=3217938) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
