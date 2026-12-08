import AdjacentEightKernel
import Adj3200001X3220000P286
import Adj3200001X3220000P287

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214529 : List Entry := [⟨2,2,5,10333196691817⟩,⟨3,11,6,10333196691691⟩,⟨11,12,2,10333196691707⟩,⟨27,9,10,10333196688809⟩,⟨2,4,11,10333196683919⟩,⟨3,19,9,10333196686507⟩,⟨11,3,8,10333196691409⟩,⟨27,21,7,10333196680753⟩]
private theorem at3214529 : Packed 3214529 :=
  packed_of_table table3214529 (by decide +kernel) ⟨p10333196691817,p10333196691691,p10333196691707,p10333196688809,p10333196683919,p10333196686507,p10333196691409,p10333196680753,True.intro⟩ (by decide +kernel)

theorem span3214529 {m : ℕ} (lo : 3214529 ≤ m) (hi : m < 3214531) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214529
  · simpa only [same] using at3214529
  · exact False.elim (no_prime_in_gap (start:=3214530) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214531 : List Entry := [⟨2,7,4,10333209549941⟩,⟨3,13,3,10333209549727⟩,⟨11,10,6,10333209549853⟩,⟨27,9,10,10333209546929⟩,⟨2,16,5,10333209548951⟩,⟨3,15,2,10333209549353⟩,⟨11,12,7,10333209549659⟩,⟨27,21,8,10333209538601⟩]
private theorem at3214531 : Packed 3214531 :=
  packed_of_table table3214531 (by decide +kernel) ⟨p10333209549941,p10333209549727,p10333209549853,p10333209546929,p10333209548951,p10333209549353,p10333209549659,p10333209538601,True.intro⟩ (by decide +kernel)

theorem span3214531 {m : ℕ} (lo : 3214531 ≤ m) (hi : m < 3214537) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214531
  · simpa only [same] using at3214531
  · exact False.elim (no_prime_in_gap (start:=3214532) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214537 : List Entry := [⟨2,2,4,10333248124361⟩,⟨3,9,5,10333248124313⟩,⟨11,10,6,10333248124261⟩,⟨27,13,9,10333248123007⟩,⟨2,11,8,10333248123841⟩,⟨3,15,2,10333248123761⟩,⟨11,16,3,10333248123389⟩,⟨27,8,12,10333248103639⟩]
private theorem at3214537 : Packed 3214537 :=
  packed_of_table table3214537 (by decide +kernel) ⟨p10333248124361,p10333248124313,p10333248124261,p10333248123007,p10333248123841,p10333248123761,p10333248123389,p10333248103639,True.intro⟩ (by decide +kernel)

theorem span3214537 {m : ℕ} (lo : 3214537 ≤ m) (hi : m < 3214543) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214537
  · simpa only [same] using at3214537
  · exact False.elim (no_prime_in_gap (start:=3214538) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3214543 : List Entry := [⟨2,7,2,10333286698837⟩,⟨3,9,7,10333286698649⟩,⟨11,2,9,10333286697703⟩,⟨27,13,3,10333286698639⟩,⟨2,11,4,10333286698753⟩,⟨3,3,8,10333286698409⟩,⟨11,17,6,10333286697199⟩,⟨27,18,5,10333286696267⟩]
private theorem at3214543 : Packed 3214543 :=
  packed_of_table table3214543 (by decide +kernel) ⟨p10333286698837,p10333286698649,p10333286697703,p10333286698639,p10333286698753,p10333286698409,p10333286697199,p10333286696267,True.intro⟩ (by decide +kernel)

theorem span3214543 {m : ℕ} (lo : 3214543 ≤ m) (hi : m < 3214559) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214543
  · simpa only [same] using at3214543
  · exact False.elim (no_prime_in_gap (start:=3214544) (ds:=[2,3,2,7,2,13,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214559 : List Entry := [⟨2,4,2,10333389564479⟩,⟨3,6,5,10333389564451⟩,⟨11,18,11,10333389553987⟩,⟨27,14,6,10333389564067⟩,⟨2,13,4,10333389564241⟩,⟨3,11,3,10333389564391⟩,⟨11,12,14,10333389422219⟩,⟨27,19,12,10333389539591⟩]
private theorem at3214559 : Packed 3214559 :=
  packed_of_table table3214559 (by decide +kernel) ⟨p10333389564479,p10333389564451,p10333389553987,p10333389564067,p10333389564241,p10333389564391,p10333389422219,p10333389539591,True.intro⟩ (by decide +kernel)

theorem span3214559 {m : ℕ} (lo : 3214559 ≤ m) (hi : m < 3214567) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214559
  · simpa only [same] using at3214559
  · exact False.elim (no_prime_in_gap (start:=3214560) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214567 : List Entry := [⟨2,2,8,10333440997049⟩,⟨3,5,6,10333440997423⟩,⟨11,13,12,10333440976531⟩,⟨27,18,11,10333440987011⟩,⟨2,16,2,10333440996503⟩,⟨3,9,7,10333440997289⟩,⟨11,26,9,10333440874951⟩,⟨27,24,4,10333440951139⟩]
private theorem at3214567 : Packed 3214567 :=
  packed_of_table table3214567 (by decide +kernel) ⟨p10333440997049,p10333440997423,p10333440976531,p10333440987011,p10333440996503,p10333440997289,p10333440874951,p10333440951139,True.intro⟩ (by decide +kernel)

theorem span3214567 {m : ℕ} (lo : 3214567 ≤ m) (hi : m < 3214571) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214567
  · simpa only [same] using at3214567
  · exact False.elim (no_prime_in_gap (start:=3214568) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214571 : List Entry := [⟨2,10,2,10333466713987⟩,⟨3,7,6,10333466713967⟩,⟨11,9,7,10333466713849⟩,⟨27,15,11,10333466705537⟩,⟨2,13,8,10333466713369⟩,⟨3,12,4,10333466713891⟩,⟨11,17,3,10333466712451⟩,⟨27,21,14,10333466560993⟩]
private theorem at3214571 : Packed 3214571 :=
  packed_of_table table3214571 (by decide +kernel) ⟨p10333466713987,p10333466713967,p10333466713849,p10333466705537,p10333466713369,p10333466713891,p10333466712451,p10333466560993,True.intro⟩ (by decide +kernel)

theorem span3214571 {m : ℕ} (lo : 3214571 ≤ m) (hi : m < 3214573) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214571
  · simpa only [same] using at3214571
  · exact False.elim (no_prime_in_gap (start:=3214572) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214573 : List Entry := [⟨2,10,4,10333479572267⟩,⟨3,13,9,10333479570943⟩,⟨11,3,8,10333479571897⟩,⟨27,2,6,10333479572291⟩,⟨2,7,10,10333479569293⟩,⟨3,15,11,10333479563801⟩,⟨11,20,3,10333479565571⟩,⟨27,9,7,10333479572153⟩]
private theorem at3214573 : Packed 3214573 :=
  packed_of_table table3214573 (by decide +kernel) ⟨p10333479572267,p10333479570943,p10333479571897,p10333479572291,p10333479569293,p10333479563801,p10333479565571,p10333479572153,True.intro⟩ (by decide +kernel)

theorem span3214573 {m : ℕ} (lo : 3214573 ≤ m) (hi : m < 3214613) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214573
  · simpa only [same] using at3214573
  · exact False.elim (no_prime_in_gap (start:=3214574) (ds:=[2,3,2,491,2,1663,2,3,2,167,2,5,2,3,2,7,2,19,2,3,2,5,2,37,2,3,2,13,2,7,2,3,2,11,2,53,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214613 : List Entry := [⟨2,5,4,10333736739757⟩,⟨3,2,6,10333736739707⟩,⟨11,12,7,10333736739467⟩,⟨27,7,9,10333736738627⟩,⟨2,4,5,10333736739743⟩,⟨3,18,10,10333736734163⟩,⟨11,14,12,10333736718667⟩,⟨27,6,13,10333736685499⟩]
private theorem at3214613 : Packed 3214613 :=
  packed_of_table table3214613 (by decide +kernel) ⟨p10333736739757,p10333736739707,p10333736739467,p10333736738627,p10333736739743,p10333736734163,p10333736718667,p10333736685499,True.intro⟩ (by decide +kernel)

theorem span3214613 {m : ℕ} (lo : 3214613 ≤ m) (hi : m < 3214619) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214613
  · simpa only [same] using at3214613
  · exact False.elim (no_prime_in_gap (start:=3214614) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214619 : List Entry := [⟨2,16,10,10333775311151⟩,⟨3,6,4,10333775315147⟩,⟨11,10,6,10333775315053⟩,⟨27,18,5,10333775312579⟩,⟨2,20,2,10333775308397⟩,⟨3,11,9,10333775313919⟩,⟨11,9,7,10333775314969⟩,⟨27,19,3,10333775311003⟩]
private theorem at3214619 : Packed 3214619 :=
  packed_of_table table3214619 (by decide +kernel) ⟨p10333775311151,p10333775315147,p10333775315053,p10333775312579,p10333775308397,p10333775313919,p10333775314969,p10333775311003,True.intro⟩ (by decide +kernel)

theorem span3214619 {m : ℕ} (lo : 3214619 ≤ m) (hi : m < 3214633) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214619
  · simpa only [same] using at3214619
  · exact False.elim (no_prime_in_gap (start:=3214620) (ds:=[2,29,2,3,2,5,2,13,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
