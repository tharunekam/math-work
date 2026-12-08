import AdjacentEightKernel
import Adj3200001X3202000P039
import Adj3200001X3202000P040

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3201487 : List Entry := [⟨2,5,4,10249519011157⟩,⟨3,11,3,10249519011079⟩,⟨11,3,8,10249519010737⟩,⟨27,21,2,10249519000249⟩,⟨2,8,13,10249518956861⟩,⟨3,17,9,10249519008419⟩,⟨11,15,11,10249519002649⟩,⟨27,22,6,10249518993421⟩]
private theorem at3201487 : Packed 3201487 :=
  packed_of_table table3201487 (by decide +kernel) ⟨p10249519011157,p10249519011079,p10249519010737,p10249519000249,p10249518956861,p10249519008419,p10249519002649,p10249518993421,True.intro⟩ (by decide +kernel)

theorem span3201487 {m : ℕ} (lo : 3201487 ≤ m) (hi : m < 3201521) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201487
  · simpa only [same] using at3201487
  · exact False.elim (no_prime_in_gap (start:=3201488) (ds:=[2,3,2,17,2,859,2,3,2,13,2,7,2,3,2,211,2,5,2,3,2,131,2,1487,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201521 : List Entry := [⟨2,2,8,10249736713001⟩,⟨3,11,3,10249736713351⟩,⟨11,17,6,10249736711791⟩,⟨27,9,5,10249736713409⟩,⟨2,19,4,10249736709253⟩,⟨3,6,7,10249736713267⟩,⟨11,18,2,10249736710867⟩,⟨27,5,9,10249736712307⟩]
private theorem at3201521 : Packed 3201521 :=
  packed_of_table table3201521 (by decide +kernel) ⟨p10249736713001,p10249736713351,p10249736711791,p10249736713409,p10249736709253,p10249736713267,p10249736710867,p10249736712307,True.intro⟩ (by decide +kernel)

theorem span3201521 {m : ℕ} (lo : 3201521 ≤ m) (hi : m < 3201529) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201521
  · simpa only [same] using at3201521
  · exact False.elim (no_prime_in_gap (start:=3201522) (ds:=[2,13,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3201529 : List Entry := [⟨2,2,4,10249787937833⟩,⟨3,6,5,10249787937811⟩,⟨11,20,3,10249787931083⟩,⟨27,5,6,10249787937799⟩,⟨2,7,13,10249787883541⟩,⟨3,3,7,10249787937673⟩,⟨11,11,12,10249787917027⟩,⟨27,24,8,10249787891059⟩]
private theorem at3201529 : Packed 3201529 :=
  packed_of_table table3201529 (by decide +kernel) ⟨p10249787937833,p10249787937811,p10249787931083,p10249787937799,p10249787883541,p10249787937673,p10249787917027,p10249787891059,True.intro⟩ (by decide +kernel)

theorem span3201529 {m : ℕ} (lo : 3201529 ≤ m) (hi : m < 3201551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201529
  · simpa only [same] using at3201529
  · exact False.elim (no_prime_in_gap (start:=3201530) (ds:=[2,3,2,677,2,5,2,3,2,11,2,7,2,3,2,5,2,107,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201551 : List Entry := [⟨2,2,4,10249928805593⟩,⟨3,3,8,10249928805161⟩,⟨11,9,5,10249928805553⟩,⟨27,5,6,10249928805559⟩,⟨2,10,10,10249928802523⟩,⟨3,16,12,10249928783881⟩,⟨11,20,3,10249928798843⟩,⟨27,11,9,10249928804383⟩]
private theorem at3201551 : Packed 3201551 :=
  packed_of_table table3201551 (by decide +kernel) ⟨p10249928805593,p10249928805161,p10249928805553,p10249928805559,p10249928802523,p10249928783881,p10249928798843,p10249928804383,True.intro⟩ (by decide +kernel)

theorem span3201551 {m : ℕ} (lo : 3201551 ≤ m) (hi : m < 3201581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201551
  · simpa only [same] using at3201551
  · exact False.elim (no_prime_in_gap (start:=3201552) (ds:=[2,137,2,3,2,19,2,17,2,3,2,149,2,5,2,3,2,7,2,29,2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201581 : List Entry := [⟨2,8,2,10250120899541⟩,⟨3,6,4,10250120899547⟩,⟨11,2,6,10250120899507⟩,⟨27,13,3,10250120899351⟩,⟨2,16,10,10250120895551⟩,⟨3,15,5,10250120898929⟩,⟨11,12,7,10250120899259⟩,⟨27,7,9,10250120898419⟩]
private theorem at3201581 : Packed 3201581 :=
  packed_of_table table3201581 (by decide +kernel) ⟨p10250120899541,p10250120899547,p10250120899507,p10250120899351,p10250120895551,p10250120898929,p10250120899259,p10250120898419,True.intro⟩ (by decide +kernel)

theorem span3201581 {m : ℕ} (lo : 3201581 ≤ m) (hi : m < 3201589) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201581
  · simpa only [same] using at3201581
  · exact False.elim (no_prime_in_gap (start:=3201582) (ds:=[2,7,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3201589 : List Entry := [⟨2,8,5,10250172124877⟩,⟨3,2,6,10250172124859⟩,⟨11,10,9,10250172123721⟩,⟨27,14,3,10250172124567⟩,⟨2,7,7,10250172124741⟩,⟨3,15,10,10250172121289⟩,⟨11,12,13,10250172070499⟩,⟨27,6,8,10250172124499⟩]
private theorem at3201589 : Packed 3201589 :=
  packed_of_table table3201589 (by decide +kernel) ⟨p10250172124877,p10250172124859,p10250172123721,p10250172124567,p10250172124741,p10250172121289,p10250172070499,p10250172124499,True.intro⟩ (by decide +kernel)

theorem span3201589 {m : ℕ} (lo : 3201589 ≤ m) (hi : m < 3201617) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201589
  · simpa only [same] using at3201589
  · exact False.elim (no_prime_in_gap (start:=3201590) (ds:=[2,3,2,17,2,5,2,3,2,101,2,13,2,3,2,5,2,593,2,3,2,7,2,617,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201617 : List Entry := [⟨2,4,2,10250351414687⟩,⟨3,6,5,10250351414659⟩,⟨11,7,3,10250351414683⟩,⟨27,9,11,10250351406761⟩,⟨2,13,4,10250351414449⟩,⟨3,2,6,10250351414627⟩,⟨11,17,9,10250351411947⟩,⟨27,21,7,10250351403601⟩]
private theorem at3201617 : Packed 3201617 :=
  packed_of_table table3201617 (by decide +kernel) ⟨p10250351414687,p10250351414659,p10250351414683,p10250351406761,p10250351414449,p10250351414627,p10250351411947,p10250351403601,True.intro⟩ (by decide +kernel)

theorem span3201617 {m : ℕ} (lo : 3201617 ≤ m) (hi : m < 3201619) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201617
  · simpa only [same] using at3201617
  · exact False.elim (no_prime_in_gap (start:=3201618) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201619 : List Entry := [⟨2,25,2,10250364146137⟩,⟨3,15,5,10250364220529⟩,⟨11,8,6,10250364221087⟩,⟨27,13,3,10250364220951⟩,⟨2,26,4,10250364099761⟩,⟨3,5,9,10250364220003⟩,⟨11,9,8,10250364220697⟩,⟨27,20,12,10250364193687⟩]
private theorem at3201619 : Packed 3201619 :=
  packed_of_table table3201619 (by decide +kernel) ⟨p10250364146137,p10250364220529,p10250364221087,p10250364220951,p10250364099761,p10250364220003,p10250364220697,p10250364193687,True.intro⟩ (by decide +kernel)

theorem span3201619 {m : ℕ} (lo : 3201619 ≤ m) (hi : m < 3201641) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201619
  · simpa only [same] using at3201619
  · exact False.elim (no_prime_in_gap (start:=3201620) (ds:=[2,3,2,23,2,5,2,3,2,29,2,983,2,3,2,5,2,1259,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201641 : List Entry := [⟨2,5,4,10250505092869⟩,⟨3,6,5,10250505092851⟩,⟨11,12,7,10250505092579⟩,⟨27,7,6,10250505092831⟩,⟨2,11,8,10250505092353⟩,⟨3,2,9,10250505091727⟩,⟨11,15,11,10250505084361⟩,⟨27,13,3,10250505092671⟩]
private theorem at3201641 : Packed 3201641 :=
  packed_of_table table3201641 (by decide +kernel) ⟨p10250505092869,p10250505092851,p10250505092579,p10250505092831,p10250505092353,p10250505091727,p10250505084361,p10250505092671,True.intro⟩ (by decide +kernel)

theorem span3201641 {m : ℕ} (lo : 3201641 ≤ m) (hi : m < 3201643) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201641
  · simpa only [same] using at3201641
  · exact False.elim (no_prime_in_gap (start:=3201642) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201643 : List Entry := [⟨2,7,10,10250517896413⟩,⟨3,21,7,10250517888337⟩,⟨11,15,2,10250517898849⟩,⟨27,10,6,10250517899357⟩,⟨2,4,11,10250517891527⟩,⟨3,24,8,10250517852643⟩,⟨11,2,9,10250517898303⟩,⟨27,13,3,10250517899239⟩]
private theorem at3201643 : Packed 3201643 :=
  packed_of_table table3201643 (by decide +kernel) ⟨p10250517896413,p10250517888337,p10250517898849,p10250517899357,p10250517891527,p10250517852643,p10250517898303,p10250517899239,True.intro⟩ (by decide +kernel)

theorem span3201643 {m : ℕ} (lo : 3201643 ≤ m) (hi : m < 3201689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201643
  · simpa only [same] using at3201643
  · exact False.elim (no_prime_in_gap (start:=3201644) (ds:=[2,3,2,37,2,11,2,3,2,7,2,5,2,3,2,653,2,17,2,3,2,5,2,7,2,3,2,11,2,1123,2,3,2,53,2,13,2,3,2,1109,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
