import AdjacentEightKernel
import Adj3200001X3220000P230

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204401 : List Entry := [⟨2,2,4,10268185768793⟩,⟨3,7,3,10268185768787⟩,⟨11,9,2,10268185768777⟩,⟨27,19,9,10268185763491⟩,⟨2,17,5,10268185767181⟩,⟨3,14,6,10268185768363⟩,⟨11,3,8,10268185768369⟩,⟨27,18,11,10268185758323⟩]
private theorem at3204401 : Packed 3204401 :=
  packed_of_table table3204401 (by decide +kernel) ⟨p10268185768793,p10268185768787,p10268185768777,p10268185763491,p10268185767181,p10268185768363,p10268185768369,p10268185758323,True.intro⟩ (by decide +kernel)

theorem span3204401 {m : ℕ} (lo : 3204401 ≤ m) (hi : m < 3204419) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204401
  · simpa only [same] using at3204401
  · exact False.elim (no_prime_in_gap (start:=3204402) (ds:=[2,43,2,3,2,19,2,13,2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204419 : List Entry := [⟨2,7,4,10268301127541⟩,⟨3,9,7,10268301127361⟩,⟨11,10,6,10268301127453⟩,⟨27,14,3,10268301127207⟩,⟨2,20,11,10268301112877⟩,⟨3,2,9,10268301126407⟩,⟨11,3,8,10268301127129⟩,⟨27,18,5,10268301124979⟩]
private theorem at3204419 : Packed 3204419 :=
  packed_of_table table3204419 (by decide +kernel) ⟨p10268301127541,p10268301127361,p10268301127453,p10268301127207,p10268301112877,p10268301126407,p10268301127129,p10268301124979,True.intro⟩ (by decide +kernel)

theorem span3204419 {m : ℕ} (lo : 3204419 ≤ m) (hi : m < 3204451) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204419
  · simpa only [same] using at3204419
  · exact False.elim (no_prime_in_gap (start:=3204420) (ds:=[2,11,2,3,2,5,2,101,2,3,2,907,2,53,2,3,2,41,2,7,2,3,2,11,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3204451 : List Entry := [⟨2,10,2,10268506211347⟩,⟨3,17,9,10268506208651⟩,⟨11,12,10,10268506208243⟩,⟨27,6,8,10268506210979⟩,⟨2,7,7,10268506211221⟩,⟨3,22,6,10268506193629⟩,⟨11,13,12,10268506190443⟩,⟨27,19,3,10268506207243⟩]
private theorem at3204451 : Packed 3204451 :=
  packed_of_table table3204451 (by decide +kernel) ⟨p10268506211347,p10268506208651,p10268506208243,p10268506210979,p10268506211221,p10268506193629,p10268506190443,p10268506207243,True.intro⟩ (by decide +kernel)

theorem span3204451 {m : ℕ} (lo : 3204451 ≤ m) (hi : m < 3204463) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204451
  · simpa only [same] using at3204451
  · exact False.elim (no_prime_in_gap (start:=3204452) (ds:=[2,3,2,5,2,211,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3204463 : List Entry := [⟨2,2,7,10268583118201⟩,⟨3,11,9,10268583117127⟩,⟨11,15,2,10268583117769⟩,⟨27,6,10,10268583115363⟩,⟨2,14,8,10268583117553⟩,⟨3,16,12,10268583096649⟩,⟨11,9,13,10268583064057⟩,⟨27,26,3,10268582996999⟩]
private theorem at3204463 : Packed 3204463 :=
  packed_of_table table3204463 (by decide +kernel) ⟨p10268583118201,p10268583117127,p10268583117769,p10268583115363,p10268583117553,p10268583096649,p10268583064057,p10268582996999,True.intro⟩ (by decide +kernel)

theorem span3204463 {m : ℕ} (lo : 3204463 ≤ m) (hi : m < 3204469) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204463
  · simpa only [same] using at3204463
  · exact False.elim (no_prime_in_gap (start:=3204464) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3204469 : List Entry := [⟨2,2,4,10268621571953⟩,⟨3,11,6,10268621571811⟩,⟨11,12,2,10268621571827⟩,⟨27,15,7,10268621571209⟩,⟨2,10,5,10268621571883⟩,⟨3,3,10,10268621568937⟩,⟨11,18,13,10268621515099⟩,⟨27,21,8,10268621560601⟩]
private theorem at3204469 : Packed 3204469 :=
  packed_of_table table3204469 (by decide +kernel) ⟨p10268621571953,p10268621571811,p10268621571827,p10268621571209,p10268621571883,p10268621568937,p10268621515099,p10268621560601,True.intro⟩ (by decide +kernel)

theorem span3204469 {m : ℕ} (lo : 3204469 ≤ m) (hi : m < 3204473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204469
  · simpa only [same] using at3204469
  · exact False.elim (no_prime_in_gap (start:=3204470) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204473 : List Entry := [⟨2,5,4,10268647207717⟩,⟨3,11,6,10268647207579⟩,⟨11,13,12,10268647186771⟩,⟨27,6,8,10268647207307⟩,⟨2,7,7,10268647207549⟩,⟨3,17,3,10268647206131⟩,⟨11,24,2,10268647161371⟩,⟨27,3,10,10268647204729⟩]
private theorem at3204473 : Packed 3204473 :=
  packed_of_table table3204473 (by decide +kernel) ⟨p10268647207717,p10268647207579,p10268647186771,p10268647207307,p10268647207549,p10268647206131,p10268647161371,p10268647204729,True.intro⟩ (by decide +kernel)

theorem span3204473 {m : ℕ} (lo : 3204473 ≤ m) (hi : m < 3204493) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204473
  · simpa only [same] using at3204473
  · exact False.elim (no_prime_in_gap (start:=3204474) (ds:=[2,5,2,3,2,173,2,7,2,3,2,5,2,11,2,3,2,109,2]) (by decide +kernel) (by omega) hi prime)

private def table3204493 : List Entry := [⟨2,11,4,10268775386953⟩,⟨3,6,2,10268775387043⟩,⟨11,17,3,10268775385459⟩,⟨27,7,6,10268775386999⟩,⟨2,4,7,10268775386879⟩,⟨3,18,13,10268775330179⟩,⟨11,15,11,10268775378529⟩,⟨27,2,9,10268775385919⟩]
private theorem at3204493 : Packed 3204493 :=
  packed_of_table table3204493 (by decide +kernel) ⟨p10268775386953,p10268775387043,p10268775385459,p10268775386999,p10268775386879,p10268775330179,p10268775378529,p10268775385919,True.intro⟩ (by decide +kernel)

theorem span3204493 {m : ℕ} (lo : 3204493 ≤ m) (hi : m < 3204503) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204493
  · simpa only [same] using at3204493
  · exact False.elim (no_prime_in_gap (start:=3204494) (ds:=[2,3,2,199,2,1051,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204503 : List Entry := [⟨2,10,4,10268839476947⟩,⟨3,9,2,10268839476977⟩,⟨11,16,6,10268839475969⟩,⟨27,18,5,10268839474427⟩,⟨2,7,10,10268839473973⟩,⟨3,3,8,10268839476569⟩,⟨11,2,12,10268839456283⟩,⟨27,6,11,10268839469107⟩]
private theorem at3204503 : Packed 3204503 :=
  packed_of_table table3204503 (by decide +kernel) ⟨p10268839476947,p10268839476977,p10268839475969,p10268839474427,p10268839473973,p10268839476569,p10268839456283,p10268839469107,True.intro⟩ (by decide +kernel)

theorem span3204503 {m : ℕ} (lo : 3204503 ≤ m) (hi : m < 3204511) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204503
  · simpa only [same] using at3204503
  · exact False.elim (no_prime_in_gap (start:=3204504) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3204511 : List Entry := [⟨2,16,5,10268890748111⟩,⟨3,6,4,10268890749107⟩,⟨11,9,8,10268890748657⟩,⟨27,7,9,10268890747979⟩,⟨2,10,10,10268890746043⟩,⟨3,11,3,10268890749031⟩,⟨11,15,11,10268890740601⟩,⟨27,18,2,10268890746563⟩]
private theorem at3204511 : Packed 3204511 :=
  packed_of_table table3204511 (by decide +kernel) ⟨p10268890748111,p10268890749107,p10268890748657,p10268890747979,p10268890746043,p10268890749031,p10268890740601,p10268890746563,True.intro⟩ (by decide +kernel)

theorem span3204511 {m : ℕ} (lo : 3204511 ≤ m) (hi : m < 3204557) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204511
  · simpa only [same] using at3204511
  · exact False.elim (no_prime_in_gap (start:=3204512) (ds:=[2,3,2,5,2,17,2,3,2,19,2,7,2,3,2,157,2,29,2,3,2,37,2,5,2,3,2,13,2,293,2,3,2,5,2,83,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204557 : List Entry := [⟨2,16,5,10269185565239⟩,⟨3,19,3,10269185562067⟩,⟨11,10,6,10269185566141⟩,⟨27,17,9,10269185563523⟩,⟨2,7,10,10269185563213⟩,⟨3,14,12,10269185545139⟩,⟨11,15,4,10269185565641⟩,⟨27,3,11,10269185558353⟩]
private theorem at3204557 : Packed 3204557 :=
  packed_of_table table3204557 (by decide +kernel) ⟨p10269185565239,p10269185562067,p10269185566141,p10269185563523,p10269185563213,p10269185545139,p10269185565641,p10269185558353,True.intro⟩ (by decide +kernel)

theorem span3204557 {m : ℕ} (lo : 3204557 ≤ m) (hi : m < 3204569) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204557
  · simpa only [same] using at3204557
  · exact False.elim (no_prime_in_gap (start:=3204558) (ds:=[2,19,2,3,2,31,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
