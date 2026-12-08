import AdjacentEightKernel
import Adj3200001X3220000P311
import Adj3200001X3220000P312

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218777 : List Entry := [⟨2,4,2,10360525375727⟩,⟨3,5,6,10360525375663⟩,⟨11,2,9,10360525374583⟩,⟨27,19,3,10360525371571⟩,⟨2,22,4,10360525358011⟩,⟨3,6,8,10360525375283⟩,⟨11,18,7,10360525372987⟩,⟨27,13,12,10360525354787⟩]
private theorem at3218777 : Packed 3218777 :=
  packed_of_table table3218777 (by decide +kernel) ⟨p10360525375727,p10360525375663,p10360525374583,p10360525371571,p10360525358011,p10360525375283,p10360525372987,p10360525354787,True.intro⟩ (by decide +kernel)

theorem span3218777 {m : ℕ} (lo : 3218777 ≤ m) (hi : m < 3218791) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218777
  · simpa only [same] using at3218777
  · exact False.elim (no_prime_in_gap (start:=3218778) (ds:=[2,1129,2,3,2,197,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3218791 : List Entry := [⟨2,5,4,10360615501669⟩,⟨3,6,5,10360615501651⟩,⟨11,15,2,10360615501081⟩,⟨27,14,6,10360615501267⟩,⟨2,2,8,10360615501241⟩,⟨3,11,3,10360615501591⟩,⟨11,17,12,10360615479359⟩,⟨27,7,9,10360615500539⟩]
private theorem at3218791 : Packed 3218791 :=
  packed_of_table table3218791 (by decide +kernel) ⟨p10360615501669,p10360615501651,p10360615501081,p10360615501267,p10360615501241,p10360615501591,p10360615479359,p10360615500539,True.intro⟩ (by decide +kernel)

theorem span3218791 {m : ℕ} (lo : 3218791 ≤ m) (hi : m < 3218807) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218791
  · simpa only [same] using at3218791
  · exact False.elim (no_prime_in_gap (start:=3218792) (ds:=[2,3,2,5,2,17,2,3,2,131,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218807 : List Entry := [⟨2,17,8,10360718501213⟩,⟨3,6,10,10360718500219⟩,⟨11,15,2,10360718502649⟩,⟨27,11,9,10360718502031⟩,⟨2,22,4,10360718485531⟩,⟨3,9,14,10360718361089⟩,⟨11,10,12,10360718482469⟩,⟨27,18,7,10360718500523⟩]
private theorem at3218807 : Packed 3218807 :=
  packed_of_table table3218807 (by decide +kernel) ⟨p10360718501213,p10360718500219,p10360718502649,p10360718502031,p10360718485531,p10360718361089,p10360718482469,p10360718500523,True.intro⟩ (by decide +kernel)

theorem span3218807 {m : ℕ} (lo : 3218807 ≤ m) (hi : m < 3218819) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218807
  · simpa only [same] using at3218807
  · exact False.elim (no_prime_in_gap (start:=3218808) (ds:=[2,11,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218819 : List Entry := [⟨2,10,2,10360795754707⟩,⟨3,6,4,10360795754747⟩,⟨11,12,7,10360795754459⟩,⟨27,2,6,10360795754723⟩,⟨2,16,5,10360795753751⟩,⟨3,13,3,10360795754527⟩,⟨11,18,10,10360795749163⟩,⟨27,11,12,10360795733963⟩]
private theorem at3218819 : Packed 3218819 :=
  packed_of_table table3218819 (by decide +kernel) ⟨p10360795754707,p10360795754747,p10360795754459,p10360795754723,p10360795753751,p10360795754527,p10360795749163,p10360795733963,True.intro⟩ (by decide +kernel)

theorem span3218819 {m : ℕ} (lo : 3218819 ≤ m) (hi : m < 3218837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218819
  · simpa only [same] using at3218819
  · exact False.elim (no_prime_in_gap (start:=3218820) (ds:=[2,1607,2,3,2,5,2,23,2,3,2,7,2,569,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218837 : List Entry := [⟨2,5,4,10360911632557⟩,⟨3,10,6,10360911632453⟩,⟨11,9,5,10360911632521⟩,⟨27,3,8,10360911632153⟩,⟨2,4,7,10360911632399⟩,⟨3,7,9,10360911631403⟩,⟨11,16,3,10360911631589⟩,⟨27,15,10,10360911628961⟩]
private theorem at3218837 : Packed 3218837 :=
  packed_of_table table3218837 (by decide +kernel) ⟨p10360911632557,p10360911632453,p10360911632521,p10360911632153,p10360911632399,p10360911631403,p10360911631589,p10360911628961,True.intro⟩ (by decide +kernel)

theorem span3218837 {m : ℕ} (lo : 3218837 ≤ m) (hi : m < 3218843) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218837
  · simpa only [same] using at3218837
  · exact False.elim (no_prime_in_gap (start:=3218838) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218843 : List Entry := [⟨2,11,4,10360950258553⟩,⟨3,5,9,10360950257491⟩,⟨11,20,3,10360950251891⟩,⟨27,2,6,10360950258611⟩,⟨2,17,5,10360950257029⟩,⟨3,18,7,10360950255899⟩,⟨11,15,11,10360950250129⟩,⟨27,6,8,10360950258227⟩]
private theorem at3218843 : Packed 3218843 :=
  packed_of_table table3218843 (by decide +kernel) ⟨p10360950258553,p10360950257491,p10360950251891,p10360950258611,p10360950257029,p10360950255899,p10360950250129,p10360950258227,True.intro⟩ (by decide +kernel)

theorem span3218843 {m : ℕ} (lo : 3218843 ≤ m) (hi : m < 3218861) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218843
  · simpa only [same] using at3218843
  · exact False.elim (no_prime_in_gap (start:=3218844) (ds:=[2,5,2,3,2,53,2,43,2,3,2,5,2,263,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218861 : List Entry := [⟨2,2,4,10361066137313⟩,⟨3,11,3,10361066137231⟩,⟨11,9,5,10361066137273⟩,⟨27,6,7,10361066137171⟩,⟨2,16,10,10361066133311⟩,⟨3,3,8,10361066136881⟩,⟨11,15,2,10361066136721⟩,⟨27,17,6,10361066135687⟩]
private theorem at3218861 : Packed 3218861 :=
  packed_of_table table3218861 (by decide +kernel) ⟨p10361066137313,p10361066137231,p10361066137273,p10361066137171,p10361066133311,p10361066136881,p10361066136721,p10361066135687,True.intro⟩ (by decide +kernel)

theorem span3218861 {m : ℕ} (lo : 3218861 ≤ m) (hi : m < 3218893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218861
  · simpa only [same] using at3218861
  · exact False.elim (no_prime_in_gap (start:=3218862) (ds:=[2,59,2,3,2,151,2,41,2,3,2,7,2,5,2,3,2,109,2,67,2,3,2,5,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3218893 : List Entry := [⟨2,16,5,10361272144439⟩,⟨3,5,6,10361272145383⟩,⟨11,10,3,10361272145401⟩,⟨27,2,9,10361272144319⟩,⟨2,19,4,10361272141261⟩,⟨3,9,10,10361272142393⟩,⟨11,6,8,10361272145011⟩,⟨27,18,11,10361272134971⟩]
private theorem at3218893 : Packed 3218893 :=
  packed_of_table table3218893 (by decide +kernel) ⟨p10361272144439,p10361272145383,p10361272145401,p10361272144319,p10361272141261,p10361272142393,p10361272145011,p10361272134971,True.intro⟩ (by decide +kernel)

theorem span3218893 {m : ℕ} (lo : 3218893 ≤ m) (hi : m < 3218911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218893
  · simpa only [same] using at3218893
  · exact False.elim (no_prime_in_gap (start:=3218894) (ds:=[2,3,2,11,2,17,2,3,2,557,2,5,2,3,2,61,2]) (by decide +kernel) (by omega) hi prime)

private def table3218911 : List Entry := [⟨2,14,4,10361388025537⟩,⟨3,17,6,10361388024263⟩,⟨11,12,5,10361388025763⟩,⟨27,10,3,10361388025889⟩,⟨2,11,8,10361388025393⟩,⟨3,18,2,10361388023339⟩,⟨11,4,9,10361388024773⟩,⟨27,6,7,10361388025771⟩]
private theorem at3218911 : Packed 3218911 :=
  packed_of_table table3218911 (by decide +kernel) ⟨p10361388025537,p10361388024263,p10361388025763,p10361388025889,p10361388025393,p10361388023339,p10361388024773,p10361388025771,True.intro⟩ (by decide +kernel)

theorem span3218911 {m : ℕ} (lo : 3218911 ≤ m) (hi : m < 3218939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218911
  · simpa only [same] using at3218911
  · exact False.elim (no_prime_in_gap (start:=3218912) (ds:=[2,3,2,5,2,13,2,3,2,607,2,19,2,3,2,71,2,7,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218939 : List Entry := [⟨2,14,4,10361568285337⟩,⟨3,2,9,10361568284567⟩,⟨11,10,6,10361568285613⟩,⟨27,13,3,10361568285511⟩,⟨2,11,8,10361568285193⟩,⟨3,21,2,10361568274777⟩,⟨11,18,5,10361568283123⟩,⟨27,15,11,10361568277217⟩]
private theorem at3218939 : Packed 3218939 :=
  packed_of_table table3218939 (by decide +kernel) ⟨p10361568285337,p10361568284567,p10361568285613,p10361568285511,p10361568285193,p10361568274777,p10361568283123,p10361568277217,True.intro⟩ (by decide +kernel)

theorem span3218939 {m : ℕ} (lo : 3218939 ≤ m) (hi : m < 3218953) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218939
  · simpa only [same] using at3218939
  · exact False.elim (no_prime_in_gap (start:=3218940) (ds:=[2,11,2,3,2,5,2,31,2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
