import AdjacentEightKernel
import Adj3200001X3220000P293
import Adj3200001X3220000P294

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215713 : List Entry := [⟨2,10,5,10340810098291⟩,⟨3,6,8,10340810097923⟩,⟨11,4,6,10340810098313⟩,⟨27,15,7,10340810097617⟩,⟨2,20,13,10340810037317⟩,⟨3,13,9,10340810096983⟩,⟨11,19,12,10340810073463⟩,⟨27,26,3,10340809976999⟩]
private theorem at3215713 : Packed 3215713 :=
  packed_of_table table3215713 (by decide +kernel) ⟨p10340810098291,p10340810097923,p10340810098313,p10340810097617,p10340810037317,p10340810096983,p10340810073463,p10340809976999,True.intro⟩ (by decide +kernel)

theorem span3215713 {m : ℕ} (lo : 3215713 ≤ m) (hi : m < 3215741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215713
  · simpa only [same] using at3215713
  · exact False.elim (no_prime_in_gap (start:=3215714) (ds:=[2,3,2,1153,2,13,2,3,2,7,2,5,2,3,2,11,2,19,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215741 : List Entry := [⟨2,2,10,10340990176057⟩,⟨3,7,6,10340990179007⟩,⟨11,15,5,10340990178457⟩,⟨27,18,11,10340990168603⟩,⟨2,22,4,10340990161363⟩,⟨3,19,9,10340990173747⟩,⟨11,5,12,10340990158351⟩,⟨27,21,2,10340990168161⟩]
private theorem at3215741 : Packed 3215741 :=
  packed_of_table table3215741 (by decide +kernel) ⟨p10340990176057,p10340990179007,p10340990178457,p10340990168603,p10340990161363,p10340990173747,p10340990158351,p10340990168161,True.intro⟩ (by decide +kernel)

theorem span3215741 {m : ℕ} (lo : 3215741 ≤ m) (hi : m < 3215743) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215741
  · simpa only [same] using at3215741
  · exact False.elim (no_prime_in_gap (start:=3215742) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215743 : List Entry := [⟨2,10,4,10341003041987⟩,⟨3,5,6,10341003041983⟩,⟨11,9,10,10341003039001⟩,⟨27,21,2,10341003031129⟩,⟨2,11,8,10341003041521⟩,⟨3,15,7,10341003041273⟩,⟨11,20,3,10341003035291⟩,⟨27,4,12,10341003021337⟩]
private theorem at3215743 : Packed 3215743 :=
  packed_of_table table3215743 (by decide +kernel) ⟨p10341003041987,p10341003041983,p10341003039001,p10341003031129,p10341003041521,p10341003041273,p10341003035291,p10341003021337,True.intro⟩ (by decide +kernel)

theorem span3215743 {m : ℕ} (lo : 3215743 ≤ m) (hi : m < 3215747) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215743
  · simpa only [same] using at3215743
  · exact False.elim (no_prime_in_gap (start:=3215744) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215747 : List Entry := [⟨2,7,4,10341028767989⟩,⟨3,6,2,10341028768003⟩,⟨11,10,3,10341028767961⟩,⟨27,3,10,10341028765009⟩,⟨2,4,5,10341028767983⟩,⟨3,23,9,10341028738199⟩,⟨11,15,7,10341028767241⟩,⟨27,16,12,10341028746313⟩]
private theorem at3215747 : Packed 3215747 :=
  packed_of_table table3215747 (by decide +kernel) ⟨p10341028767989,p10341028768003,p10341028767961,p10341028765009,p10341028767983,p10341028738199,p10341028767241,p10341028746313,True.intro⟩ (by decide +kernel)

theorem span3215747 {m : ℕ} (lo : 3215747 ≤ m) (hi : m < 3215749) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215747
  · simpa only [same] using at3215747
  · exact False.elim (no_prime_in_gap (start:=3215748) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215749 : List Entry := [⟨2,2,5,10341041630977⟩,⟨3,3,7,10341041630833⟩,⟨11,10,9,10341041629801⟩,⟨27,15,10,10341041627393⟩,⟨2,20,2,10341041624237⟩,⟨3,21,11,10341041612137⟩,⟨11,17,12,10341041608679⟩,⟨27,14,15,10341041258551⟩]
private theorem at3215749 : Packed 3215749 :=
  packed_of_table table3215749 (by decide +kernel) ⟨p10341041630977,p10341041630833,p10341041629801,p10341041627393,p10341041624237,p10341041612137,p10341041608679,p10341041258551,True.intro⟩ (by decide +kernel)

theorem span3215749 {m : ℕ} (lo : 3215749 ≤ m) (hi : m < 3215759) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215749
  · simpa only [same] using at3215749
  · exact False.elim (no_prime_in_gap (start:=3215750) (ds:=[2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215759 : List Entry := [⟨2,5,8,10341105945637⟩,⟨3,3,7,10341105945913⟩,⟨11,2,6,10341105946027⟩,⟨27,15,5,10341105945473⟩,⟨2,17,10,10341105941461⟩,⟨3,22,3,10341105928369⟩,⟨11,18,2,10341105943507⟩,⟨27,6,11,10341105938179⟩]
private theorem at3215759 : Packed 3215759 :=
  packed_of_table table3215759 (by decide +kernel) ⟨p10341105945637,p10341105945913,p10341105946027,p10341105945473,p10341105941461,p10341105928369,p10341105943507,p10341105938179,True.intro⟩ (by decide +kernel)

theorem span3215759 {m : ℕ} (lo : 3215759 ≤ m) (hi : m < 3215761) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215759
  · simpa only [same] using at3215759
  · exact False.elim (no_prime_in_gap (start:=3215760) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215761 : List Entry := [⟨2,7,4,10341118809101⟩,⟨3,3,5,10341118809097⟩,⟨11,8,3,10341118809107⟩,⟨27,2,6,10341118809083⟩,⟨2,10,2,10341118809067⟩,⟨3,5,9,10341118807963⟩,⟨11,15,7,10341118808353⟩,⟨27,9,10,10341118806089⟩]
private theorem at3215761 : Packed 3215761 :=
  packed_of_table table3215761 (by decide +kernel) ⟨p10341118809101,p10341118809097,p10341118809107,p10341118809083,p10341118809067,p10341118807963,p10341118808353,p10341118806089,True.intro⟩ (by decide +kernel)

theorem span3215761 {m : ℕ} (lo : 3215761 ≤ m) (hi : m < 3215777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215761
  · simpa only [same] using at3215761
  · exact False.elim (no_prime_in_gap (start:=3215762) (ds:=[2,3,2,5,2,127,2,3,2,13,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215777 : List Entry := [⟨2,2,8,10341221713289⟩,⟨3,18,7,10341221710979⟩,⟨11,4,9,10341221712581⟩,⟨27,5,6,10341221713687⟩,⟨2,16,5,10341221712719⟩,⟨3,15,11,10341221705201⟩,⟨11,17,3,10341221712139⟩,⟨27,6,10,10341221710723⟩]
private theorem at3215777 : Packed 3215777 :=
  packed_of_table table3215777 (by decide +kernel) ⟨p10341221713289,p10341221710979,p10341221712581,p10341221713687,p10341221712719,p10341221705201,p10341221712139,p10341221710723,True.intro⟩ (by decide +kernel)

theorem span3215777 {m : ℕ} (lo : 3215777 ≤ m) (hi : m < 3215783) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215777
  · simpa only [same] using at3215777
  · exact False.elim (no_prime_in_gap (start:=3215778) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215783 : List Entry := [⟨2,16,2,10341260302103⟩,⟨3,9,7,10341260302889⟩,⟨11,15,4,10341260302481⟩,⟨27,10,3,10341260303057⟩,⟨2,2,11,10341260295169⟩,⟨3,6,8,10341260302643⟩,⟨11,4,9,10341260301941⟩,⟨27,18,5,10341260300507⟩]
private theorem at3215783 : Packed 3215783 :=
  packed_of_table table3215783 (by decide +kernel) ⟨p10341260302103,p10341260302889,p10341260302481,p10341260303057,p10341260295169,p10341260302643,p10341260301941,p10341260300507,True.intro⟩ (by decide +kernel)

theorem span3215783 {m : ℕ} (lo : 3215783 ≤ m) (hi : m < 3215789) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215783
  · simpa only [same] using at3215783
  · exact False.elim (no_prime_in_gap (start:=3215784) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215789 : List Entry := [⟨2,10,4,10341298892459⟩,⟨3,6,7,10341298892347⟩,⟨11,17,3,10341298890931⟩,⟨27,13,6,10341298892251⟩,⟨2,4,13,10341298838231⟩,⟨3,3,8,10341298892081⟩,⟨11,18,2,10341298889947⟩,⟨27,5,9,10341298891387⟩]
private theorem at3215789 : Packed 3215789 :=
  packed_of_table table3215789 (by decide +kernel) ⟨p10341298892459,p10341298892347,p10341298890931,p10341298892251,p10341298838231,p10341298892081,p10341298889947,p10341298891387,True.intro⟩ (by decide +kernel)

theorem span3215789 {m : ℕ} (lo : 3215789 ≤ m) (hi : m < 3215809) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215789
  · simpa only [same] using at3215789
  · exact False.elim (no_prime_in_gap (start:=3215790) (ds:=[2,23,2,3,2,5,2,13,2,3,2,137,2,71,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
