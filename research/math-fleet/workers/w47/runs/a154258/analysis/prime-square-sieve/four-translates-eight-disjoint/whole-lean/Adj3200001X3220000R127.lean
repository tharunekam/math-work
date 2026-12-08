import AdjacentEightKernel
import Adj3200001X3220000P310

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218503 : List Entry := [⟨2,7,4,10358761560989⟩,⟨3,14,6,10358761560571⟩,⟨11,9,7,10358761560817⟩,⟨27,15,5,10358761560401⟩,⟨2,8,11,10358761553069⟩,⟨3,5,9,10358761559851⟩,⟨11,3,8,10358761560577⟩,⟨27,19,3,10358761556851⟩]
private theorem at3218503 : Packed 3218503 :=
  packed_of_table table3218503 (by decide +kernel) ⟨p10358761560989,p10358761560571,p10358761560817,p10358761560401,p10358761553069,p10358761559851,p10358761560577,p10358761556851,True.intro⟩ (by decide +kernel)

theorem span3218503 {m : ℕ} (lo : 3218503 ≤ m) (hi : m < 3218533) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218503
  · simpa only [same] using at3218503
  · exact False.elim (no_prime_in_gap (start:=3218504) (ds:=[2,3,2,29,2,7,2,3,2,31,2,5,2,3,2,37,2,587,2,3,2,5,2,13,2,3,2,53,2]) (by decide +kernel) (by omega) hi prime)

private def table3218533 : List Entry := [⟨2,4,5,10358954672063⟩,⟨3,10,6,10358954671973⟩,⟨11,6,4,10358954672083⟩,⟨27,19,9,10358954666779⟩,⟨2,7,10,10358954669053⟩,⟨3,14,3,10358954671711⟩,⟨11,15,11,10358954663569⟩,⟨27,21,2,10358954661169⟩]
private theorem at3218533 : Packed 3218533 :=
  packed_of_table table3218533 (by decide +kernel) ⟨p10358954672063,p10358954671973,p10358954672083,p10358954666779,p10358954669053,p10358954671711,p10358954663569,p10358954661169,True.intro⟩ (by decide +kernel)

theorem span3218533 {m : ℕ} (lo : 3218533 ≤ m) (hi : m < 3218569) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218533
  · simpa only [same] using at3218533
  · exact False.elim (no_prime_in_gap (start:=3218534) (ds:=[2,3,2,7,2,79,2,3,2,19,2,5,2,3,2,149,2,7,2,3,2,5,2,97,2,3,2,127,2,911,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3218569 : List Entry := [⟨2,2,4,10359186407753⟩,⟨3,9,7,10359186407561⟩,⟨11,15,5,10359186407137⟩,⟨27,19,9,10359186402451⟩,⟨2,7,2,10359186407749⟩,⟨3,12,8,10359186407179⟩,⟨11,17,3,10359186406171⟩,⟨27,18,10,10359186402179⟩]
private theorem at3218569 : Packed 3218569 :=
  packed_of_table table3218569 (by decide +kernel) ⟨p10359186407753,p10359186407561,p10359186407137,p10359186402451,p10359186407749,p10359186407179,p10359186406171,p10359186402179,True.intro⟩ (by decide +kernel)

theorem span3218569 {m : ℕ} (lo : 3218569 ≤ m) (hi : m < 3218587) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218569
  · simpa only [same] using at3218569
  · exact False.elim (no_prime_in_gap (start:=3218570) (ds:=[2,3,2,251,2,5,2,3,2,7,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218587 : List Entry := [⟨2,22,8,10359302258419⟩,⟨3,6,5,10359302276539⟩,⟨11,15,4,10359302275961⟩,⟨27,3,11,10359302268673⟩,⟨2,20,13,10359302215517⟩,⟨3,9,7,10359302276369⟩,⟨11,24,10,10359302227187⟩,⟨27,4,12,10359302255857⟩]
private theorem at3218587 : Packed 3218587 :=
  packed_of_table table3218587 (by decide +kernel) ⟨p10359302258419,p10359302276539,p10359302275961,p10359302268673,p10359302215517,p10359302276369,p10359302227187,p10359302255857,True.intro⟩ (by decide +kernel)

theorem span3218587 {m : ℕ} (lo : 3218587 ≤ m) (hi : m < 3218609) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218587
  · simpa only [same] using at3218587
  · exact False.elim (no_prime_in_gap (start:=3218588) (ds:=[2,3,2,167,2,7,2,3,2,23,2,179,2,3,2,733,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218609 : List Entry := [⟨2,8,5,10359443894837⟩,⟨3,6,7,10359443894707⟩,⟨11,9,8,10359443894417⟩,⟨27,7,6,10359443894831⟩,⟨2,14,4,10359443894497⟩,⟨3,15,2,10359443894273⟩,⟨11,17,9,10359443892139⟩,⟨27,18,10,10359443889299⟩]
private theorem at3218609 : Packed 3218609 :=
  packed_of_table table3218609 (by decide +kernel) ⟨p10359443894837,p10359443894707,p10359443894417,p10359443894831,p10359443894497,p10359443894273,p10359443892139,p10359443889299,True.intro⟩ (by decide +kernel)

theorem span3218609 {m : ℕ} (lo : 3218609 ≤ m) (hi : m < 3218629) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218609
  · simpa only [same] using at3218609
  · exact False.elim (no_prime_in_gap (start:=3218610) (ds:=[2,11,2,3,2,5,2,373,2,3,2,7,2,29,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3218629 : List Entry := [⟨2,7,7,10359572639461⟩,⟨3,9,2,10359572639609⟩,⟨11,12,5,10359572639483⟩,⟨27,13,6,10359572639371⟩,⟨2,16,10,10359572635631⟩,⟨3,11,3,10359572639551⟩,⟨11,3,8,10359572639209⟩,⟨27,2,9,10359572638511⟩]
private theorem at3218629 : Packed 3218629 :=
  packed_of_table table3218629 (by decide +kernel) ⟨p10359572639461,p10359572639609,p10359572639483,p10359572639371,p10359572635631,p10359572639551,p10359572639209,p10359572638511,True.intro⟩ (by decide +kernel)

theorem span3218629 {m : ℕ} (lo : 3218629 ≤ m) (hi : m < 3218639) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218629
  · simpa only [same] using at3218629
  · exact False.elim (no_prime_in_gap (start:=3218630) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218639 : List Entry := [⟨2,10,7,10359637012099⟩,⟨3,7,6,10359637012247⟩,⟨11,15,8,10359637011281⟩,⟨27,14,3,10359637011967⟩,⟨2,2,10,10359637009297⟩,⟨3,19,9,10359637006987⟩,⟨11,24,2,10359636965963⟩,⟨27,11,12,10359636991523⟩]
private theorem at3218639 : Packed 3218639 :=
  packed_of_table table3218639 (by decide +kernel) ⟨p10359637012099,p10359637012247,p10359637011281,p10359637011967,p10359637009297,p10359637006987,p10359636965963,p10359636991523,True.intro⟩ (by decide +kernel)

theorem span3218639 {m : ℕ} (lo : 3218639 ≤ m) (hi : m < 3218641) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218639
  · simpa only [same] using at3218639
  · exact False.elim (no_prime_in_gap (start:=3218640) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3218641 : List Entry := [⟨2,7,2,10359649886869⟩,⟨3,9,7,10359649886681⟩,⟨11,16,6,10359649885841⟩,⟨27,5,9,10359649885747⟩,⟨2,19,4,10359649882693⟩,⟨3,17,3,10359649885283⟩,⟨11,15,10,10359649883257⟩,⟨27,21,13,10359649821673⟩]
private theorem at3218641 : Packed 3218641 :=
  packed_of_table table3218641 (by decide +kernel) ⟨p10359649886869,p10359649886681,p10359649885841,p10359649885747,p10359649882693,p10359649885283,p10359649883257,p10359649821673,True.intro⟩ (by decide +kernel)

theorem span3218641 {m : ℕ} (lo : 3218641 ≤ m) (hi : m < 3218653) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218641
  · simpa only [same] using at3218641
  · exact False.elim (no_prime_in_gap (start:=3218642) (ds:=[2,3,2,5,2,103,2,3,2,457,2]) (by decide +kernel) (by omega) hi prime)

private def table3218653 : List Entry := [⟨2,7,4,10359727134389⟩,⟨3,5,3,10359727134403⟩,⟨11,4,6,10359727134353⟩,⟨27,13,9,10359727133047⟩,⟨2,8,7,10359727134221⟩,⟨3,12,8,10359727133827⟩,⟨11,15,2,10359727133809⟩,⟨27,3,10,10359727131409⟩]
private theorem at3218653 : Packed 3218653 :=
  packed_of_table table3218653 (by decide +kernel) ⟨p10359727134389,p10359727134403,p10359727134353,p10359727133047,p10359727134221,p10359727133827,p10359727133809,p10359727131409,True.intro⟩ (by decide +kernel)

theorem span3218653 {m : ℕ} (lo : 3218653 ≤ m) (hi : m < 3218659) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218653
  · simpa only [same] using at3218653
  · exact False.elim (no_prime_in_gap (start:=3218654) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3218659 : List Entry := [⟨2,2,7,10359765758113⟩,⟨3,6,4,10359765758267⟩,⟨11,10,3,10359765758233⟩,⟨27,9,2,10359765758273⟩,⟨2,17,5,10359765756661⟩,⟨3,7,6,10359765758207⟩,⟨11,15,8,10359765757241⟩,⟨27,4,12,10359765737569⟩]
private theorem at3218659 : Packed 3218659 :=
  packed_of_table table3218659 (by decide +kernel) ⟨p10359765758113,p10359765758267,p10359765758233,p10359765758273,p10359765756661,p10359765758207,p10359765757241,p10359765737569,True.intro⟩ (by decide +kernel)

theorem span3218659 {m : ℕ} (lo : 3218659 ≤ m) (hi : m < 3218669) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218659
  · simpa only [same] using at3218659
  · exact False.elim (no_prime_in_gap (start:=3218660) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
