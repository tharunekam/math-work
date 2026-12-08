import AdjacentEightKernel
import Adj3200001X3220000P299
import Adj3200001X3220000P300

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216601 : List Entry := [⟨2,2,10,10346521990177⟩,⟨3,11,3,10346521993111⟩,⟨11,15,8,10346521992161⟩,⟨27,7,6,10346521993151⟩,⟨2,22,4,10346521975483⟩,⟨3,9,7,10346521993001⟩,⟨11,18,2,10346521990627⟩,⟨27,19,9,10346521987891⟩]
private theorem at3216601 : Packed 3216601 :=
  packed_of_table table3216601 (by decide +kernel) ⟨p10346521990177,p10346521993111,p10346521992161,p10346521993151,p10346521975483,p10346521993001,p10346521990627,p10346521987891,True.intro⟩ (by decide +kernel)

theorem span3216601 {m : ℕ} (lo : 3216601 ≤ m) (hi : m < 3216611) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216601
  · simpa only [same] using at3216601
  · exact False.elim (no_prime_in_gap (start:=3216602) (ds:=[2,3,2,5,2,281,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216611 : List Entry := [⟨2,2,5,10346586325297⟩,⟨3,9,7,10346586325121⟩,⟨11,16,9,10346586323189⟩,⟨27,17,3,10346586323747⟩,⟨2,10,8,10346586324827⟩,⟨3,21,11,10346586306457⟩,⟨11,13,12,10346586304363⟩,⟨27,24,4,10346586278971⟩]
private theorem at3216611 : Packed 3216611 :=
  packed_of_table table3216611 (by decide +kernel) ⟨p10346586325297,p10346586325121,p10346586323189,p10346586323747,p10346586324827,p10346586306457,p10346586304363,p10346586278971,True.intro⟩ (by decide +kernel)

theorem span3216611 {m : ℕ} (lo : 3216611 ≤ m) (hi : m < 3216613) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216611
  · simpa only [same] using at3216611
  · exact False.elim (no_prime_in_gap (start:=3216612) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216613 : List Entry := [⟨2,5,4,10346599191757⟩,⟨3,6,8,10346599191323⟩,⟨11,7,6,10346599191703⟩,⟨27,2,9,10346599190639⟩,⟨2,8,7,10346599191581⟩,⟨3,21,10,10346599177801⟩,⟨11,20,3,10346599185011⟩,⟨27,13,12,10346599170827⟩]
private theorem at3216613 : Packed 3216613 :=
  packed_of_table table3216613 (by decide +kernel) ⟨p10346599191757,p10346599191323,p10346599191703,p10346599190639,p10346599191581,p10346599177801,p10346599185011,p10346599170827,True.intro⟩ (by decide +kernel)

theorem span3216613 {m : ℕ} (lo : 3216613 ≤ m) (hi : m < 3216637) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216613
  · simpa only [same] using at3216613
  · exact False.elim (no_prime_in_gap (start:=3216614) (ds:=[2,3,2,97,2,7,2,3,2,53,2,5,2,3,2,13,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216637 : List Entry := [⟨2,7,7,10346753589589⟩,⟨3,9,5,10346753589713⟩,⟨11,6,8,10346753589331⟩,⟨27,13,6,10346753589499⟩,⟨2,23,2,10346753561113⟩,⟨3,18,10,10346753584163⟩,⟨11,15,13,10346753534881⟩,⟨27,3,11,10346753581873⟩]
private theorem at3216637 : Packed 3216637 :=
  packed_of_table table3216637 (by decide +kernel) ⟨p10346753589589,p10346753589713,p10346753589331,p10346753589499,p10346753561113,p10346753584163,p10346753534881,p10346753581873,True.intro⟩ (by decide +kernel)

theorem span3216637 {m : ℕ} (lo : 3216637 ≤ m) (hi : m < 3216649) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216637
  · simpa only [same] using at3216637
  · exact False.elim (no_prime_in_gap (start:=3216638) (ds:=[2,3,2,389,2,19,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3216649 : List Entry := [⟨2,2,4,10346830789193⟩,⟨3,7,3,10346830789187⟩,⟨11,9,2,10346830789177⟩,⟨27,5,9,10346830788067⟩,⟨2,8,5,10346830789157⟩,⟨3,15,10,10346830785569⟩,⟨11,17,6,10346830787551⟩,⟨27,18,11,10346830778723⟩]
private theorem at3216649 : Packed 3216649 :=
  packed_of_table table3216649 (by decide +kernel) ⟨p10346830789193,p10346830789187,p10346830789177,p10346830788067,p10346830789157,p10346830785569,p10346830787551,p10346830778723,True.intro⟩ (by decide +kernel)

theorem span3216649 {m : ℕ} (lo : 3216649 ≤ m) (hi : m < 3216659) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216649
  · simpa only [same] using at3216649
  · exact False.elim (no_prime_in_gap (start:=3216650) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216659 : List Entry := [⟨2,2,4,10346895122273⟩,⟨3,11,6,10346895122131⟩,⟨11,9,5,10346895122233⟩,⟨27,15,7,10346895121529⟩,⟨2,8,11,10346895114341⟩,⟨3,13,15,10346894749951⟩,⟨11,4,9,10346895121133⟩,⟨27,27,2,10346894925889⟩]
private theorem at3216659 : Packed 3216659 :=
  packed_of_table table3216659 (by decide +kernel) ⟨p10346895122273,p10346895122131,p10346895122233,p10346895121529,p10346895114341,p10346894749951,p10346895121133,p10346894925889,True.intro⟩ (by decide +kernel)

theorem span3216659 {m : ℕ} (lo : 3216659 ≤ m) (hi : m < 3216667) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216659
  · simpa only [same] using at3216659
  · exact False.elim (no_prime_in_gap (start:=3216660) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216667 : List Entry := [⟨2,5,4,10346946588877⟩,⟨3,6,5,10346946588859⟩,⟨11,3,8,10346946588457⟩,⟨27,9,11,10346946580961⟩,⟨2,7,7,10346946588709⟩,⟨3,11,3,10346946588799⟩,⟨11,14,12,10346946567787⟩,⟨27,22,6,10346946571141⟩]
private theorem at3216667 : Packed 3216667 :=
  packed_of_table table3216667 (by decide +kernel) ⟨p10346946588877,p10346946588859,p10346946588457,p10346946580961,p10346946588709,p10346946588799,p10346946567787,p10346946571141,True.intro⟩ (by decide +kernel)

theorem span3216667 {m : ℕ} (lo : 3216667 ≤ m) (hi : m < 3216671) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216667
  · simpa only [same] using at3216667
  · exact False.elim (no_prime_in_gap (start:=3216668) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216671 : List Entry := [⟨2,5,4,10346972322229⟩,⟨3,19,9,10346972316907⟩,⟨11,20,3,10346972315483⟩,⟨27,13,6,10346972321971⟩,⟨2,7,8,10346972321789⟩,⟨3,3,11,10346972314321⟩,⟨11,15,13,10346972267353⟩,⟨27,18,2,10346972319683⟩]
private theorem at3216671 : Packed 3216671 :=
  packed_of_table table3216671 (by decide +kernel) ⟨p10346972322229,p10346972316907,p10346972315483,p10346972321971,p10346972321789,p10346972314321,p10346972267353,p10346972319683,True.intro⟩ (by decide +kernel)

theorem span3216671 {m : ℕ} (lo : 3216671 ≤ m) (hi : m < 3216677) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216671
  · simpa only [same] using at3216671
  · exact False.elim (no_prime_in_gap (start:=3216672) (ds:=[2,311,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216677 : List Entry := [⟨2,7,4,10347010922309⟩,⟨3,17,6,10347010920671⟩,⟨11,10,9,10347010921129⟩,⟨27,8,12,10347010901599⟩,⟨2,11,8,10347010921801⟩,⟨3,18,11,10347010911827⟩,⟨11,9,10,10347010919281⟩,⟨27,15,14,10347010779617⟩]
private theorem at3216677 : Packed 3216677 :=
  packed_of_table table3216677 (by decide +kernel) ⟨p10347010922309,p10347010920671,p10347010921129,p10347010901599,p10347010921801,p10347010911827,p10347010919281,p10347010779617,True.intro⟩ (by decide +kernel)

theorem span3216677 {m : ℕ} (lo : 3216677 ≤ m) (hi : m < 3216683) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216677
  · simpa only [same] using at3216677
  · exact False.elim (no_prime_in_gap (start:=3216678) (ds:=[2,1429,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216683 : List Entry := [⟨2,5,4,10347049522477⟩,⟨3,6,2,10347049522483⟩,⟨11,9,7,10347049522297⟩,⟨27,11,6,10347049522363⟩,⟨2,4,5,10347049522463⟩,⟨3,13,9,10347049521103⟩,⟨11,16,3,10347049521509⟩,⟨27,12,8,10347049521931⟩]
private theorem at3216683 : Packed 3216683 :=
  packed_of_table table3216683 (by decide +kernel) ⟨p10347049522477,p10347049522483,p10347049522297,p10347049522363,p10347049522463,p10347049521103,p10347049521509,p10347049521931,True.intro⟩ (by decide +kernel)

theorem span3216683 {m : ℕ} (lo : 3216683 ≤ m) (hi : m < 3216691) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216683
  · simpa only [same] using at3216683
  · exact False.elim (no_prime_in_gap (start:=3216684) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
