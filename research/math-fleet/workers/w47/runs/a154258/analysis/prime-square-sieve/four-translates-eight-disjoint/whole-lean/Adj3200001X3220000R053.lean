import AdjacentEightKernel
import Adj3200001X3220000P248
import Adj3200001X3220000P249

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207689 : List Entry := [⟨2,4,2,10289268720719⟩,⟨3,12,4,10289268720571⟩,⟨11,10,3,10289268720673⟩,⟨27,7,9,10289268719579⟩,⟨2,16,5,10289268719711⟩,⟨3,17,6,10289268719063⟩,⟨11,9,8,10289268720257⟩,⟨27,15,10,10289268717113⟩]
private theorem at3207689 : Packed 3207689 :=
  packed_of_table table3207689 (by decide +kernel) ⟨p10289268720719,p10289268720571,p10289268720673,p10289268719579,p10289268719711,p10289268719063,p10289268720257,p10289268717113,True.intro⟩ (by decide +kernel)

theorem span3207689 {m : ℕ} (lo : 3207689 ≤ m) (hi : m < 3207691) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207689
  · simpa only [same] using at3207689
  · exact False.elim (no_prime_in_gap (start:=3207690) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207691 : List Entry := [⟨2,5,4,10289281551469⟩,⟨3,3,5,10289281551457⟩,⟨11,18,8,10289281548467⟩,⟨27,10,6,10289281551389⟩,⟨2,2,7,10289281551313⟩,⟨3,11,3,10289281551391⟩,⟨11,9,10,10289281548433⟩,⟨27,15,2,10289281550897⟩]
private theorem at3207691 : Packed 3207691 :=
  packed_of_table table3207691 (by decide +kernel) ⟨p10289281551469,p10289281551457,p10289281548467,p10289281551389,p10289281551313,p10289281551391,p10289281548433,p10289281550897,True.intro⟩ (by decide +kernel)

theorem span3207691 {m : ℕ} (lo : 3207691 ≤ m) (hi : m < 3207697) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207691
  · simpa only [same] using at3207691
  · exact False.elim (no_prime_in_gap (start:=3207692) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207697 : List Entry := [⟨2,17,10,10289320039189⟩,⟨3,9,2,10289320043777⟩,⟨11,16,3,10289320042829⟩,⟨27,3,8,10289320043393⟩,⟨2,22,4,10289320026091⟩,⟨3,14,6,10289320043371⟩,⟨11,10,12,10289320023029⟩,⟨27,7,9,10289320042667⟩]
private theorem at3207697 : Packed 3207697 :=
  packed_of_table table3207697 (by decide +kernel) ⟨p10289320039189,p10289320043777,p10289320042829,p10289320043393,p10289320026091,p10289320043371,p10289320023029,p10289320042667,True.intro⟩ (by decide +kernel)

theorem span3207697 {m : ℕ} (lo : 3207697 ≤ m) (hi : m < 3207707) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207697
  · simpa only [same] using at3207697
  · exact False.elim (no_prime_in_gap (start:=3207698) (ds:=[2,3,2,7,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207707 : List Entry := [⟨2,4,7,10289384197679⟩,⟨3,10,6,10289384197733⟩,⟨11,15,2,10289384197249⟩,⟨27,12,4,10289384197723⟩,⟨2,7,10,10289384194813⟩,⟨3,11,9,10289384196607⟩,⟨11,19,12,10289384172943⟩,⟨27,9,11,10289384189921⟩]
private theorem at3207707 : Packed 3207707 :=
  packed_of_table table3207707 (by decide +kernel) ⟨p10289384197679,p10289384197733,p10289384197249,p10289384197723,p10289384194813,p10289384196607,p10289384172943,p10289384189921,True.intro⟩ (by decide +kernel)

theorem span3207707 {m : ℕ} (lo : 3207707 ≤ m) (hi : m < 3207727) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207707
  · simpa only [same] using at3207707
  · exact False.elim (no_prime_in_gap (start:=3207708) (ds:=[2,71,2,3,2,17,2,5,2,3,2,29,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207727 : List Entry := [⟨2,10,4,10289512506467⟩,⟨3,6,5,10289512506499⟩,⟨11,12,7,10289512506227⟩,⟨27,2,9,10289512505399⟩,⟨2,4,10,10289512503503⟩,⟨3,11,3,10289512506439⟩,⟨11,15,2,10289512505929⟩,⟨27,3,11,10289512498633⟩]
private theorem at3207727 : Packed 3207727 :=
  packed_of_table table3207727 (by decide +kernel) ⟨p10289512506467,p10289512506499,p10289512506227,p10289512505399,p10289512503503,p10289512506439,p10289512505929,p10289512498633,True.intro⟩ (by decide +kernel)

theorem span3207727 {m : ℕ} (lo : 3207727 ≤ m) (hi : m < 3207733) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207727
  · simpa only [same] using at3207727
  · exact False.elim (no_prime_in_gap (start:=3207728) (ds:=[2,3,2,113,2]) (by decide +kernel) (by omega) hi prime)

private def table3207733 : List Entry := [⟨2,7,7,10289550999109⟩,⟨3,2,6,10289550999227⟩,⟨11,15,11,10289550990769⟩,⟨27,12,8,10289550998731⟩,⟨2,16,2,10289550998303⟩,⟨3,19,3,10289550995107⟩,⟨11,23,9,10289550969487⟩,⟨27,3,10,10289550996289⟩]
private theorem at3207733 : Packed 3207733 :=
  packed_of_table table3207733 (by decide +kernel) ⟨p10289550999109,p10289550999227,p10289550990769,p10289550998731,p10289550998303,p10289550995107,p10289550969487,p10289550996289,True.intro⟩ (by decide +kernel)

theorem span3207733 {m : ℕ} (lo : 3207733 ≤ m) (hi : m < 3207739) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207733
  · simpa only [same] using at3207733
  · exact False.elim (no_prime_in_gap (start:=3207734) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3207739 : List Entry := [⟨2,2,4,10289589492113⟩,⟨3,11,6,10289589491971⟩,⟨11,15,8,10289589491081⟩,⟨27,5,9,10289589490987⟩,⟨2,7,2,10289589492109⟩,⟨3,6,7,10289589491947⟩,⟨11,20,3,10289589485363⟩,⟨27,3,10,10289589489121⟩]
private theorem at3207739 : Packed 3207739 :=
  packed_of_table table3207739 (by decide +kernel) ⟨p10289589492113,p10289589491971,p10289589491081,p10289589490987,p10289589492109,p10289589491947,p10289589485363,p10289589489121,True.intro⟩ (by decide +kernel)

theorem span3207739 {m : ℕ} (lo : 3207739 ≤ m) (hi : m < 3207749) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207739
  · simpa only [same] using at3207739
  · exact False.elim (no_prime_in_gap (start:=3207740) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207749 : List Entry := [⟨2,2,5,10289653646977⟩,⟨3,9,7,10289653646801⟩,⟨11,16,6,10289653645961⟩,⟨27,18,11,10289653636523⟩,⟨2,11,8,10289653646473⟩,⟨3,19,3,10289653642819⟩,⟨11,10,9,10289653645801⟩,⟨27,4,12,10289653626289⟩]
private theorem at3207749 : Packed 3207749 :=
  packed_of_table table3207749 (by decide +kernel) ⟨p10289653646977,p10289653646801,p10289653645961,p10289653636523,p10289653646473,p10289653642819,p10289653645801,p10289653626289,True.intro⟩ (by decide +kernel)

theorem span3207749 {m : ℕ} (lo : 3207749 ≤ m) (hi : m < 3207767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207749
  · simpa only [same] using at3207749
  · exact False.elim (no_prime_in_gap (start:=3207750) (ds:=[2,19,2,3,2,5,2,7,2,3,2,109,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207767 : List Entry := [⟨2,11,4,10289769126193⟩,⟨3,12,8,10289769125707⟩,⟨11,20,6,10289769119471⟩,⟨27,9,7,10289769126113⟩,⟨2,7,10,10289769123253⟩,⟨3,17,9,10289769123539⟩,⟨11,10,12,10289769105509⟩,⟨27,13,3,10289769126079⟩]
private theorem at3207767 : Packed 3207767 :=
  packed_of_table table3207767 (by decide +kernel) ⟨p10289769126193,p10289769125707,p10289769119471,p10289769126113,p10289769123253,p10289769123539,p10289769105509,p10289769126079,True.intro⟩ (by decide +kernel)

theorem span3207767 {m : ℕ} (lo : 3207767 ≤ m) (hi : m < 3207769) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207767
  · simpa only [same] using at3207767
  · exact False.elim (no_prime_in_gap (start:=3207768) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207769 : List Entry := [⟨2,10,7,10289781957139⟩,⟨3,13,6,10289781957067⟩,⟨11,18,4,10289781954779⟩,⟨27,6,8,10289781956939⟩,⟨2,16,5,10289781956351⟩,⟨3,14,3,10289781956983⟩,⟨11,23,9,10289781927559⟩,⟨27,21,2,10289781946441⟩]
private theorem at3207769 : Packed 3207769 :=
  packed_of_table table3207769 (by decide +kernel) ⟨p10289781957139,p10289781957067,p10289781954779,p10289781956939,p10289781956351,p10289781956983,p10289781927559,p10289781946441,True.intro⟩ (by decide +kernel)

theorem span3207769 {m : ℕ} (lo : 3207769 ≤ m) (hi : m < 3207779) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207769
  · simpa only [same] using at3207769
  · exact False.elim (no_prime_in_gap (start:=3207770) (ds:=[2,3,2,439,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
