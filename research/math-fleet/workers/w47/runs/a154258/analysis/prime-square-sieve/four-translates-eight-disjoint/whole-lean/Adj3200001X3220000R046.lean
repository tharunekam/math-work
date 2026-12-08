import AdjacentEightKernel
import Adj3200001X3220000P242
import Adj3200001X3220000P243

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206773 : List Entry := [⟨2,7,4,10283393073509⟩,⟨3,5,6,10283393073463⟩,⟨11,15,2,10283393072929⟩,⟨27,19,3,10283393069371⟩,⟨2,10,5,10283393073451⟩,⟨3,13,9,10283393072143⟩,⟨11,18,7,10283393070787⟩,⟨27,21,8,10283393062169⟩]
private theorem at3206773 : Packed 3206773 :=
  packed_of_table table3206773 (by decide +kernel) ⟨p10283393073509,p10283393073463,p10283393072929,p10283393069371,p10283393073451,p10283393072143,p10283393070787,p10283393062169,True.intro⟩ (by decide +kernel)

theorem span3206773 {m : ℕ} (lo : 3206773 ≤ m) (hi : m < 3206783) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206773
  · simpa only [same] using at3206773
  · exact False.elim (no_prime_in_gap (start:=3206774) (ds:=[2,3,2,7,2,233,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206783 : List Entry := [⟨2,4,2,10283457209087⟩,⟨3,2,6,10283457209027⟩,⟨11,16,3,10283457208109⟩,⟨27,6,7,10283457208939⟩,⟨2,7,8,10283457208637⟩,⟨3,14,9,10283457207559⟩,⟨11,10,12,10283457188309⟩,⟨27,9,13,10283457154793⟩]
private theorem at3206783 : Packed 3206783 :=
  packed_of_table table3206783 (by decide +kernel) ⟨p10283457209087,p10283457209027,p10283457208109,p10283457208939,p10283457208637,p10283457207559,p10283457188309,p10283457154793,True.intro⟩ (by decide +kernel)

theorem span3206783 {m : ℕ} (lo : 3206783 ≤ m) (hi : m < 3206789) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206783
  · simpa only [same] using at3206783
  · exact False.elim (no_prime_in_gap (start:=3206784) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206789 : List Entry := [⟨2,2,5,10283495690497⟩,⟨3,3,8,10283495690081⟩,⟨11,10,3,10283495690473⟩,⟨27,8,12,10283495669791⟩,⟨2,17,10,10283495685901⟩,⟨3,11,9,10283495689279⟩,⟨11,12,7,10283495690219⟩,⟨27,21,13,10283495625313⟩]
private theorem at3206789 : Packed 3206789 :=
  packed_of_table table3206789 (by decide +kernel) ⟨p10283495690497,p10283495690081,p10283495690473,p10283495669791,p10283495685901,p10283495689279,p10283495690219,p10283495625313,True.intro⟩ (by decide +kernel)

theorem span3206789 {m : ℕ} (lo : 3206789 ≤ m) (hi : m < 3206809) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206789
  · simpa only [same] using at3206789
  · exact False.elim (no_prime_in_gap (start:=3206790) (ds:=[2,7,2,3,2,5,2,11,2,3,2,13,2,1601,2,3,2,709,2]) (by decide +kernel) (by omega) hi prime)

private def table3206809 : List Entry := [⟨2,17,5,10283623960861⟩,⟨3,6,4,10283623962467⟩,⟨11,8,6,10283623962407⟩,⟨27,3,10,10283623959481⟩,⟨2,10,13,10283623908139⟩,⟨3,13,3,10283623962247⟩,⟨11,15,8,10283623961441⟩,⟨27,21,2,10283623951561⟩]
private theorem at3206809 : Packed 3206809 :=
  packed_of_table table3206809 (by decide +kernel) ⟨p10283623960861,p10283623962467,p10283623962407,p10283623959481,p10283623908139,p10283623962247,p10283623961441,p10283623951561,True.intro⟩ (by decide +kernel)

theorem span3206809 {m : ℕ} (lo : 3206809 ≤ m) (hi : m < 3206813) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206809
  · simpa only [same] using at3206809
  · exact False.elim (no_prime_in_gap (start:=3206810) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206813 : List Entry := [⟨2,7,2,10283649616957⟩,⟨3,2,3,10283649616967⟩,⟨11,12,5,10283649616811⟩,⟨27,11,6,10283649616843⟩,⟨2,13,8,10283649616297⟩,⟨3,15,7,10283649616193⟩,⟨11,18,4,10283649614387⟩,⟨27,17,9,10283649614243⟩]
private theorem at3206813 : Packed 3206813 :=
  packed_of_table table3206813 (by decide +kernel) ⟨p10283649616957,p10283649616967,p10283649616811,p10283649616843,p10283649616297,p10283649616193,p10283649614387,p10283649614243,True.intro⟩ (by decide +kernel)

theorem span3206813 {m : ℕ} (lo : 3206813 ≤ m) (hi : m < 3206837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206813
  · simpa only [same] using at3206813
  · exact False.elim (no_prime_in_gap (start:=3206814) (ds:=[2,5,2,3,2,7,2,23,2,3,2,5,2,13,2,3,2,61,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206837 : List Entry := [⟨2,2,4,10283803544561⟩,⟨3,10,9,10283803543361⟩,⟨11,16,6,10283803543529⟩,⟨27,15,7,10283803543817⟩,⟨2,7,2,10283803544557⟩,⟨3,19,15,10283803168291⟩,⟨11,9,10,10283803541521⟩,⟨27,3,11,10283803536673⟩]
private theorem at3206837 : Packed 3206837 :=
  packed_of_table table3206837 (by decide +kernel) ⟨p10283803544561,p10283803543361,p10283803543529,p10283803543817,p10283803544557,p10283803168291,p10283803541521,p10283803536673,True.intro⟩ (by decide +kernel)

theorem span3206837 {m : ℕ} (lo : 3206837 ≤ m) (hi : m < 3206843) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206837
  · simpa only [same] using at3206837
  · exact False.elim (no_prime_in_gap (start:=3206838) (ds:=[2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206843 : List Entry := [⟨2,11,4,10283842026553⟩,⟨3,9,2,10283842026617⟩,⟨11,15,7,10283842025881⟩,⟨27,3,8,10283842026233⟩,⟨2,17,10,10283842022029⟩,⟨3,5,12,10283842005911⟩,⟨11,16,6,10283842025609⟩,⟨27,18,5,10283842024067⟩]
private theorem at3206843 : Packed 3206843 :=
  packed_of_table table3206843 (by decide +kernel) ⟨p10283842026553,p10283842026617,p10283842025881,p10283842026233,p10283842022029,p10283842005911,p10283842025609,p10283842024067,True.intro⟩ (by decide +kernel)

theorem span3206843 {m : ℕ} (lo : 3206843 ≤ m) (hi : m < 3206873) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206843
  · simpa only [same] using at3206843
  · exact False.elim (no_prime_in_gap (start:=3206844) (ds:=[2,5,2,3,2,29,2,101,2,3,2,5,2,31,2,3,2,7,2,11,2,3,2,23,2,139,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206873 : List Entry := [⟨2,8,2,10284034438109⟩,⟨3,6,5,10284034438099⟩,⟨11,7,3,10284034438123⟩,⟨27,5,6,10284034438087⟩,⟨2,25,10,10284034360081⟩,⟨3,11,9,10284034436887⟩,⟨11,12,7,10284034437827⟩,⟨27,3,8,10284034437713⟩]
private theorem at3206873 : Packed 3206873 :=
  packed_of_table table3206873 (by decide +kernel) ⟨p10284034438109,p10284034438099,p10284034438123,p10284034438087,p10284034360081,p10284034436887,p10284034437827,p10284034437713,True.intro⟩ (by decide +kernel)

theorem span3206873 {m : ℕ} (lo : 3206873 ≤ m) (hi : m < 3206881) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206873
  · simpa only [same] using at3206873
  · exact False.elim (no_prime_in_gap (start:=3206874) (ds:=[2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3206881 : List Entry := [⟨2,4,2,10284085748159⟩,⟨3,3,5,10284085748137⟩,⟨11,9,4,10284085748129⟩,⟨27,12,8,10284085747603⟩,⟨2,23,10,10284085716481⟩,⟨3,11,3,10284085748071⟩,⟨11,15,7,10284085747393⟩,⟨27,2,9,10284085747031⟩]
private theorem at3206881 : Packed 3206881 :=
  packed_of_table table3206881 (by decide +kernel) ⟨p10284085748159,p10284085748137,p10284085748129,p10284085747603,p10284085716481,p10284085748071,p10284085747393,p10284085747031,True.intro⟩ (by decide +kernel)

theorem span3206881 {m : ℕ} (lo : 3206881 ≤ m) (hi : m < 3206887) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206881
  · simpa only [same] using at3206881
  · exact False.elim (no_prime_in_gap (start:=3206882) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206887 : List Entry := [⟨2,13,4,10284124230529⟩,⟨3,5,3,10284124230763⟩,⟨11,12,7,10284124230467⟩,⟨27,7,6,10284124230719⟩,⟨2,4,11,10284124222847⟩,⟨3,6,5,10284124230739⟩,⟨11,15,2,10284124230169⟩,⟨27,9,10,10284124227737⟩]
private theorem at3206887 : Packed 3206887 :=
  packed_of_table table3206887 (by decide +kernel) ⟨p10284124230529,p10284124230763,p10284124230467,p10284124230719,p10284124222847,p10284124230739,p10284124230169,p10284124227737,True.intro⟩ (by decide +kernel)

theorem span3206887 {m : ℕ} (lo : 3206887 ≤ m) (hi : m < 3206891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206887
  · simpa only [same] using at3206887
  · exact False.elim (no_prime_in_gap (start:=3206888) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
