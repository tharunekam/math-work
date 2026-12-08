import AdjacentEightKernel
import Adj3200001X3220000P230
import Adj3200001X3220000P231

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204569 : List Entry := [⟨2,7,7,10269262475581⟩,⟨3,14,6,10269262475323⟩,⟨11,9,5,10269262475713⟩,⟨27,19,3,10269262471603⟩,⟨2,16,10,10269262471751⟩,⟨3,10,15,10269262103609⟩,⟨11,12,2,10269262475627⟩,⟨27,18,11,10269262465283⟩]
private theorem at3204569 : Packed 3204569 :=
  packed_of_table table3204569 (by decide +kernel) ⟨p10269262475581,p10269262475323,p10269262475713,p10269262471603,p10269262471751,p10269262103609,p10269262475627,p10269262465283,True.intro⟩ (by decide +kernel)

theorem span3204569 {m : ℕ} (lo : 3204569 ≤ m) (hi : m < 3204581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204569
  · simpa only [same] using at3204569
  · exact False.elim (no_prime_in_gap (start:=3204570) (ds:=[2,761,2,3,2,5,2,241,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204581 : List Entry := [⟨2,4,2,10269339385559⟩,⟨3,2,6,10269339385499⟩,⟨11,9,7,10269339385369⟩,⟨27,10,9,10269339384377⟩,⟨2,7,4,10269339385541⟩,⟨3,3,8,10269339385121⟩,⟨11,15,5,10269339384937⟩,⟨27,19,3,10269339381403⟩]
private theorem at3204581 : Packed 3204581 :=
  packed_of_table table3204581 (by decide +kernel) ⟨p10269339385559,p10269339385499,p10269339385369,p10269339384377,p10269339385541,p10269339385121,p10269339384937,p10269339381403,True.intro⟩ (by decide +kernel)

theorem span3204581 {m : ℕ} (lo : 3204581 ≤ m) (hi : m < 3204611) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204581
  · simpa only [same] using at3204581
  · exact False.elim (no_prime_in_gap (start:=3204582) (ds:=[2,719,2,3,2,29,2,97,2,3,2,7,2,5,2,3,2,197,2,41,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204611 : List Entry := [⟨2,7,7,10269531661141⟩,⟨3,6,4,10269531661307⟩,⟨11,8,6,10269531661247⟩,⟨27,15,10,10269531657713⟩,⟨2,4,11,10269531653399⟩,⟨3,14,3,10269531660943⟩,⟨11,18,2,10269531658747⟩,⟨27,5,12,10269531640607⟩]
private theorem at3204611 : Packed 3204611 :=
  packed_of_table table3204611 (by decide +kernel) ⟨p10269531661141,p10269531661307,p10269531661247,p10269531657713,p10269531653399,p10269531660943,p10269531658747,p10269531640607,True.intro⟩ (by decide +kernel)

theorem span3204611 {m : ℕ} (lo : 3204611 ≤ m) (hi : m < 3204631) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204611
  · simpa only [same] using at3204611
  · exact False.elim (no_prime_in_gap (start:=3204612) (ds:=[2,23,2,3,2,13,2,11,2,3,2,89,2,5,2,3,2,101,2]) (by decide +kernel) (by omega) hi prime)

private def table3204631 : List Entry := [⟨2,2,8,10269659845721⟩,⟨3,13,3,10269659845927⟩,⟨11,12,5,10269659846003⟩,⟨27,14,6,10269659845747⟩,⟨2,10,10,10269659843083⟩,⟨3,18,2,10269659843579⟩,⟨11,4,9,10269659845013⟩,⟨27,9,11,10269659838233⟩]
private theorem at3204631 : Packed 3204631 :=
  packed_of_table table3204631 (by decide +kernel) ⟨p10269659845721,p10269659845927,p10269659846003,p10269659845747,p10269659843083,p10269659843579,p10269659845013,p10269659838233,True.intro⟩ (by decide +kernel)

theorem span3204631 {m : ℕ} (lo : 3204631 ≤ m) (hi : m < 3204647) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204631
  · simpa only [same] using at3204631
  · exact False.elim (no_prime_in_gap (start:=3204632) (ds:=[2,3,2,5,2,179,2,3,2,11,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204647 : List Entry := [⟨2,2,4,10269762394601⟩,⟨3,12,8,10269762394027⟩,⟨11,18,5,10269762392011⟩,⟨27,10,6,10269762394517⟩,⟨2,8,2,10269762394589⟩,⟨3,15,10,10269762390977⟩,⟨11,23,3,10269762365959⟩,⟨27,11,9,10269762393391⟩]
private theorem at3204647 : Packed 3204647 :=
  packed_of_table table3204647 (by decide +kernel) ⟨p10269762394601,p10269762394027,p10269762392011,p10269762394517,p10269762394589,p10269762390977,p10269762365959,p10269762393391,True.intro⟩ (by decide +kernel)

theorem span3204647 {m : ℕ} (lo : 3204647 ≤ m) (hi : m < 3204667) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204647
  · simpa only [same] using at3204647
  · exact False.elim (no_prime_in_gap (start:=3204648) (ds:=[2,7,2,3,2,17,2,5,2,3,2,23,2,43,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204667 : List Entry := [⟨2,5,4,10269890580877⟩,⟨3,6,2,10269890580883⟩,⟨11,7,6,10269890580823⟩,⟨27,13,9,10269890579527⟩,⟨2,2,7,10269890580721⟩,⟨3,15,10,10269890577257⟩,⟨11,12,5,10269890580731⟩,⟨27,22,12,10269890542469⟩]
private theorem at3204667 : Packed 3204667 :=
  packed_of_table table3204667 (by decide +kernel) ⟨p10269890580877,p10269890580883,p10269890580823,p10269890579527,p10269890580721,p10269890577257,p10269890580731,p10269890542469,True.intro⟩ (by decide +kernel)

theorem span3204667 {m : ℕ} (lo : 3204667 ≤ m) (hi : m < 3204679) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204667
  · simpa only [same] using at3204667
  · exact False.elim (no_prime_in_gap (start:=3204668) (ds:=[2,3,2,521,2,19,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3204679 : List Entry := [⟨2,7,2,10269967493029⟩,⟨3,13,6,10269967492747⟩,⟨11,15,5,10269967492417⟩,⟨27,5,9,10269967491907⟩,⟨2,11,8,10269967492513⟩,⟨3,3,11,10269967485121⟩,⟨11,12,14,10269967350779⟩,⟨27,21,7,10269967481953⟩]
private theorem at3204679 : Packed 3204679 :=
  packed_of_table table3204679 (by decide +kernel) ⟨p10269967493029,p10269967492747,p10269967492417,p10269967491907,p10269967492513,p10269967485121,p10269967350779,p10269967481953,True.intro⟩ (by decide +kernel)

theorem span3204679 {m : ℕ} (lo : 3204679 ≤ m) (hi : m < 3204689) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204679
  · simpa only [same] using at3204679
  · exact False.elim (no_prime_in_gap (start:=3204680) (ds:=[2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204689 : List Entry := [⟨2,4,2,10270031586719⟩,⟨3,11,6,10270031586571⟩,⟨11,9,8,10270031586257⟩,⟨27,7,9,10270031585579⟩,⟨2,17,4,10270031585117⟩,⟨3,18,7,10270031583971⟩,⟨11,20,3,10270031579963⟩,⟨27,6,13,10270031532451⟩]
private theorem at3204689 : Packed 3204689 :=
  packed_of_table table3204689 (by decide +kernel) ⟨p10270031586719,p10270031586571,p10270031586257,p10270031585579,p10270031585117,p10270031583971,p10270031579963,p10270031532451,True.intro⟩ (by decide +kernel)

theorem span3204689 {m : ℕ} (lo : 3204689 ≤ m) (hi : m < 3204697) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204689
  · simpa only [same] using at3204689
  · exact False.elim (no_prime_in_gap (start:=3204690) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204697 : List Entry := [⟨2,11,8,10270082861281⟩,⟨3,10,6,10270082861693⟩,⟨11,20,3,10270082855051⟩,⟨27,2,9,10270082860679⟩,⟨2,17,5,10270082860189⟩,⟨3,12,4,10270082861659⟩,⟨11,13,12,10270082840851⟩,⟨27,3,10,10270082858809⟩]
private theorem at3204697 : Packed 3204697 :=
  packed_of_table table3204697 (by decide +kernel) ⟨p10270082861281,p10270082861693,p10270082855051,p10270082860679,p10270082860189,p10270082861659,p10270082840851,p10270082858809,True.intro⟩ (by decide +kernel)

theorem span3204697 {m : ℕ} (lo : 3204697 ≤ m) (hi : m < 3204701) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204697
  · simpa only [same] using at3204697
  · exact False.elim (no_prime_in_gap (start:=3204698) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204701 : List Entry := [⟨2,10,8,10270108498907⟩,⟨3,14,3,10270108499023⟩,⟨11,18,4,10270108496819⟩,⟨27,7,6,10270108499351⟩,⟨2,2,10,10270108496377⟩,⟨3,17,9,10270108496651⟩,⟨11,9,11,10270108491457⟩,⟨27,19,12,10270108474511⟩]
private theorem at3204701 : Packed 3204701 :=
  packed_of_table table3204701 (by decide +kernel) ⟨p10270108498907,p10270108499023,p10270108496819,p10270108499351,p10270108496377,p10270108496651,p10270108491457,p10270108474511,True.intro⟩ (by decide +kernel)

theorem span3204701 {m : ℕ} (lo : 3204701 ≤ m) (hi : m < 3204739) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204701
  · simpa only [same] using at3204701
  · exact False.elim (no_prime_in_gap (start:=3204702) (ds:=[2,29,2,3,2,11,2,109,2,3,2,83,2,5,2,3,2,7,2,13,2,3,2,5,2,71,2,3,2,887,2,7,2,3,2,797,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
