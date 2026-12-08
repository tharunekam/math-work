import AdjacentEightKernel
import Adj3200001X3220000P315
import Adj3200001X3220000P316

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219659 : List Entry := [⟨2,2,5,10366204076257⟩,⟨3,13,6,10366204075987⟩,⟨11,12,2,10366204076147⟩,⟨27,6,8,10366204075859⟩,⟨2,19,4,10366204072093⟩,⟨3,22,3,10366204058569⟩,⟨11,18,13,10366204019419⟩,⟨27,25,9,10366204000127⟩]
private theorem at3219659 : Packed 3219659 :=
  packed_of_table table3219659 (by decide +kernel) ⟨p10366204076257,p10366204075987,p10366204076147,p10366204075859,p10366204072093,p10366204058569,p10366204019419,p10366204000127,True.intro⟩ (by decide +kernel)

theorem span3219659 {m : ℕ} (lo : 3219659 ≤ m) (hi : m < 3219707) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219659
  · simpa only [same] using at3219659
  · exact False.elim (no_prime_in_gap (start:=3219660) (ds:=[2,269,2,3,2,5,2,11,2,3,2,7,2,179,2,3,2,103,2,1319,2,3,2,19,2,5,2,3,2,11,2,31,2,3,2,5,2,13,2,3,2,23,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219707 : List Entry := [⟨2,7,4,10366513165829⟩,⟨3,10,6,10366513165733⟩,⟨11,4,9,10366513164701⟩,⟨27,19,3,10366513161691⟩,⟨2,11,8,10366513165321⟩,⟨3,18,2,10366513163267⟩,⟨11,9,10,10366513162801⟩,⟨27,21,11,10366513147009⟩]
private theorem at3219707 : Packed 3219707 :=
  packed_of_table table3219707 (by decide +kernel) ⟨p10366513165829,p10366513165733,p10366513164701,p10366513161691,p10366513165321,p10366513163267,p10366513162801,p10366513147009,True.intro⟩ (by decide +kernel)

theorem span3219707 {m : ℕ} (lo : 3219707 ≤ m) (hi : m < 3219757) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219707
  · simpa only [same] using at3219707
  · exact False.elim (no_prime_in_gap (start:=3219708) (ds:=[2,113,2,3,2,7,2,5,2,3,2,1009,2,19,2,3,2,5,2,7,2,3,2,661,2,11,2,3,2,107,2,163,2,3,2,641,2,5,2,3,2,13,2,109,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219757 : List Entry := [⟨2,17,2,10366835137453⟩,⟨3,6,8,10366835138603⟩,⟨11,18,4,10366835136467⟩,⟨27,19,3,10366835134891⟩,⟨2,4,10,10366835136023⟩,⟨3,21,5,10366835128081⟩,⟨11,25,6,10366835063971⟩,⟨27,3,11,10366835131153⟩]
private theorem at3219757 : Packed 3219757 :=
  packed_of_table table3219757 (by decide +kernel) ⟨p10366835137453,p10366835138603,p10366835136467,p10366835134891,p10366835136023,p10366835128081,p10366835063971,p10366835131153,True.intro⟩ (by decide +kernel)

theorem span3219757 {m : ℕ} (lo : 3219757 ≤ m) (hi : m < 3219761) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219757
  · simpa only [same] using at3219757
  · exact False.elim (no_prime_in_gap (start:=3219758) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219761 : List Entry := [⟨2,10,4,10366860897059⟩,⟨3,13,6,10366860896827⟩,⟨11,6,8,10366860896683⟩,⟨27,19,9,10366860891811⟩,⟨2,2,10,10366860894097⟩,⟨3,18,7,10366860894371⟩,⟨11,24,5,10366860850739⟩,⟨27,9,11,10366860889193⟩]
private theorem at3219761 : Packed 3219761 :=
  packed_of_table table3219761 (by decide +kernel) ⟨p10366860897059,p10366860896827,p10366860896683,p10366860891811,p10366860894097,p10366860894371,p10366860850739,p10366860889193,True.intro⟩ (by decide +kernel)

theorem span3219761 {m : ℕ} (lo : 3219761 ≤ m) (hi : m < 3219767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219761
  · simpa only [same] using at3219761
  · exact False.elim (no_prime_in_gap (start:=3219762) (ds:=[2,61,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219767 : List Entry := [⟨2,7,4,10366899534269⟩,⟨3,5,3,10366899534283⟩,⟨11,9,7,10366899534097⟩,⟨27,6,8,10366899533867⟩,⟨2,2,11,10366899526369⟩,⟨3,11,6,10366899534139⟩,⟨11,4,9,10366899533141⟩,⟨27,15,10,10366899530681⟩]
private theorem at3219767 : Packed 3219767 :=
  packed_of_table table3219767 (by decide +kernel) ⟨p10366899534269,p10366899534283,p10366899534097,p10366899533867,p10366899526369,p10366899534139,p10366899533141,p10366899530681,True.intro⟩ (by decide +kernel)

theorem span3219767 {m : ℕ} (lo : 3219767 ≤ m) (hi : m < 3219781) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219767
  · simpa only [same] using at3219767
  · exact False.elim (no_prime_in_gap (start:=3219768) (ds:=[2,7,2,3,2,151,2,5,2,3,2,71,2]) (by decide +kernel) (by omega) hi prime)

private def table3219781 : List Entry := [⟨2,4,2,10366989687959⟩,⟨3,13,3,10366989687727⟩,⟨11,15,7,10366989687193⟩,⟨27,14,6,10366989687547⟩,⟨2,8,5,10366989687917⟩,⟨3,21,8,10366989676577⟩,⟨11,12,10,10366989684803⟩,⟨27,6,11,10366989680059⟩]
private theorem at3219781 : Packed 3219781 :=
  packed_of_table table3219781 (by decide +kernel) ⟨p10366989687959,p10366989687727,p10366989687193,p10366989687547,p10366989687917,p10366989676577,p10366989684803,p10366989680059,True.intro⟩ (by decide +kernel)

theorem span3219781 {m : ℕ} (lo : 3219781 ≤ m) (hi : m < 3219787) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219781
  · simpa only [same] using at3219781
  · exact False.elim (no_prime_in_gap (start:=3219782) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219787 : List Entry := [⟨2,11,4,10367028325273⟩,⟨3,3,8,10367028324929⟩,⟨11,12,7,10367028325067⟩,⟨27,21,11,10367028306529⟩,⟨2,23,5,10367028296689⟩,⟨3,7,9,10367028324203⟩,⟨11,19,12,10367028300463⟩,⟨27,9,13,10367028271073⟩]
private theorem at3219787 : Packed 3219787 :=
  packed_of_table table3219787 (by decide +kernel) ⟨p10367028325273,p10367028324929,p10367028325067,p10367028306529,p10367028296689,p10367028324203,p10367028300463,p10367028271073,True.intro⟩ (by decide +kernel)

theorem span3219787 {m : ℕ} (lo : 3219787 ≤ m) (hi : m < 3219847) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219787
  · simpa only [same] using at3219787
  · exact False.elim (no_prime_in_gap (start:=3219788) (ds:=[2,3,2,761,2,23,2,3,2,7,2,11,2,3,2,53,2,5,2,3,2,181,2,7,2,3,2,5,2,17,2,3,2,11,2,739,2,3,2,13,2,47,2,3,2,1627,2,5,2,3,2,7,2,29,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219847 : List Entry := [⟨2,7,10,10367414700373⟩,⟨3,5,9,10367414702251⟩,⟨11,10,6,10367414703301⟩,⟨27,3,8,10367414702993⟩,⟨2,19,4,10367414699221⟩,⟨3,17,3,10367414701811⟩,⟨11,15,7,10367414702641⟩,⟨27,4,12,10367414682697⟩]
private theorem at3219847 : Packed 3219847 :=
  packed_of_table table3219847 (by decide +kernel) ⟨p10367414700373,p10367414702251,p10367414703301,p10367414702993,p10367414699221,p10367414701811,p10367414702641,p10367414682697,True.intro⟩ (by decide +kernel)

theorem span3219847 {m : ℕ} (lo : 3219847 ≤ m) (hi : m < 3219857) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219847
  · simpa only [same] using at3219847
  · exact False.elim (no_prime_in_gap (start:=3219848) (ds:=[2,3,2,17,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219857 : List Entry := [⟨2,10,5,10367479100371⟩,⟨3,9,7,10367479100249⟩,⟨11,4,9,10367479099301⟩,⟨27,2,6,10367479100411⟩,⟨2,11,8,10367479099921⟩,⟨3,14,12,10367479079339⟩,⟨11,18,4,10367479097867⟩,⟨27,22,3,10367479082761⟩]
private theorem at3219857 : Packed 3219857 :=
  packed_of_table table3219857 (by decide +kernel) ⟨p10367479100371,p10367479100249,p10367479099301,p10367479100411,p10367479099921,p10367479079339,p10367479097867,p10367479082761,True.intro⟩ (by decide +kernel)

theorem span3219857 {m : ℕ} (lo : 3219857 ≤ m) (hi : m < 3219859) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219857
  · simpa only [same] using at3219857
  · exact False.elim (no_prime_in_gap (start:=3219858) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3219859 : List Entry := [⟨2,5,4,10367491979869⟩,⟨3,3,5,10367491979857⟩,⟨11,8,6,10367491979807⟩,⟨27,11,9,10367491978663⟩,⟨2,7,7,10367491979701⟩,⟨3,18,2,10367491977299⟩,⟨11,16,3,10367491978901⟩,⟨27,21,11,10367491961041⟩]
private theorem at3219859 : Packed 3219859 :=
  packed_of_table table3219859 (by decide +kernel) ⟨p10367491979869,p10367491979857,p10367491979807,p10367491978663,p10367491979701,p10367491977299,p10367491978901,p10367491961041,True.intro⟩ (by decide +kernel)

theorem span3219859 {m : ℕ} (lo : 3219859 ≤ m) (hi : m < 3219863) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219859
  · simpa only [same] using at3219859
  · exact False.elim (no_prime_in_gap (start:=3219860) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
