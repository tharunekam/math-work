import AdjacentEightKernel
import Adj3200001X3220000P210
import Adj3200001X3220000P211

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3201067 : List Entry := [⟨2,13,4,10246829938249⟩,⟨3,15,10,10246829934857⟩,⟨11,9,7,10246829938297⟩,⟨27,7,6,10246829938439⟩,⟨2,17,5,10246829936869⟩,⟨3,18,11,10246829927987⟩,⟨11,5,12,10246829917759⟩,⟨27,23,9,10246829908703⟩]
private theorem at3201067 : Packed 3201067 :=
  packed_of_table table3201067 (by decide +kernel) ⟨p10246829938249,p10246829934857,p10246829938297,p10246829938439,p10246829936869,p10246829927987,p10246829917759,p10246829908703,True.intro⟩ (by decide +kernel)

theorem span3201067 {m : ℕ} (lo : 3201067 ≤ m) (hi : m < 3201103) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201067
  · simpa only [same] using at3201067
  · exact False.elim (no_prime_in_gap (start:=3201068) (ds:=[2,3,2,23,2,157,2,3,2,11,2,7,2,3,2,17,2,5,2,3,2,307,2,31,2,3,2,5,2,61,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3201103 : List Entry := [⟨2,8,7,10247060416421⟩,⟨3,9,2,10247060416577⟩,⟨11,4,6,10247060416553⟩,⟨27,11,9,10247060415391⟩,⟨2,10,10,10247060413531⟩,⟨3,12,8,10247060416027⟩,⟨11,16,3,10247060415629⟩,⟨27,3,11,10247060408713⟩]
private theorem at3201103 : Packed 3201103 :=
  packed_of_table table3201103 (by decide +kernel) ⟨p10247060416421,p10247060416577,p10247060416553,p10247060415391,p10247060413531,p10247060416027,p10247060415629,p10247060408713,True.intro⟩ (by decide +kernel)

theorem span3201103 {m : ℕ} (lo : 3201103 ≤ m) (hi : m < 3201109) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201103
  · simpa only [same] using at3201103
  · exact False.elim (no_prime_in_gap (start:=3201104) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3201109 : List Entry := [⟨2,7,4,10247098829861⟩,⟨3,19,12,10247098804967⟩,⟨11,10,3,10247098829833⟩,⟨27,14,6,10247098829467⟩,⟨2,2,7,10247098829713⟩,⟨3,18,13,10247098773011⟩,⟨11,15,2,10247098829281⟩,⟨27,9,10,10247098826849⟩]
private theorem at3201109 : Packed 3201109 :=
  packed_of_table table3201109 (by decide +kernel) ⟨p10247098829861,p10247098804967,p10247098829833,p10247098829467,p10247098829713,p10247098773011,p10247098829281,p10247098826849,True.intro⟩ (by decide +kernel)

theorem span3201109 {m : ℕ} (lo : 3201109 ≤ m) (hi : m < 3201113) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201109
  · simpa only [same] using at3201109
  · exact False.elim (no_prime_in_gap (start:=3201110) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201113 : List Entry := [⟨2,10,7,10247124438547⟩,⟨3,11,3,10247124438679⟩,⟨11,18,10,10247124433171⟩,⟨27,21,2,10247124427849⟩,⟨2,17,5,10247124437149⟩,⟨3,3,8,10247124438329⟩,⟨11,20,9,10247124430859⟩,⟨27,22,6,10247124421021⟩]
private theorem at3201113 : Packed 3201113 :=
  packed_of_table table3201113 (by decide +kernel) ⟨p10247124438547,p10247124438679,p10247124433171,p10247124427849,p10247124437149,p10247124438329,p10247124430859,p10247124421021,True.intro⟩ (by decide +kernel)

theorem span3201113 {m : ℕ} (lo : 3201113 ≤ m) (hi : m < 3201131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201113
  · simpa only [same] using at3201113
  · exact False.elim (no_prime_in_gap (start:=3201114) (ds:=[2,5,2,3,2,107,2,7,2,3,2,5,2,953,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201131 : List Entry := [⟨2,11,8,10247239678633⟩,⟨3,3,7,10247239678993⟩,⟨11,9,4,10247239679129⟩,⟨27,14,3,10247239678807⟩,⟨2,2,11,10247239671241⟩,⟨3,13,6,10247239678867⟩,⟨11,15,2,10247239678561⟩,⟨27,18,10,10247239673579⟩]
private theorem at3201131 : Packed 3201131 :=
  packed_of_table table3201131 (by decide +kernel) ⟨p10247239678633,p10247239678993,p10247239679129,p10247239678807,p10247239671241,p10247239678867,p10247239678561,p10247239673579,True.intro⟩ (by decide +kernel)

theorem span3201131 {m : ℕ} (lo : 3201131 ≤ m) (hi : m < 3201161) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201131
  · simpa only [same] using at3201131
  · exact False.elim (no_prime_in_gap (start:=3201132) (ds:=[2,13,2,3,2,103,2,19,2,3,2,11,2,5,2,3,2,7,2,17,2,3,2,5,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201161 : List Entry := [⟨2,16,5,10247431746911⟩,⟨3,6,7,10247431747747⟩,⟨11,10,3,10247431747873⟩,⟨27,9,2,10247431747913⟩,⟨2,8,10,10247431744877⟩,⟨3,18,11,10247431737419⟩,⟨11,15,4,10247431747313⟩,⟨27,5,6,10247431747879⟩]
private theorem at3201161 : Packed 3201161 :=
  packed_of_table table3201161 (by decide +kernel) ⟨p10247431746911,p10247431747747,p10247431747873,p10247431747913,p10247431744877,p10247431737419,p10247431747313,p10247431747879,True.intro⟩ (by decide +kernel)

theorem span3201161 {m : ℕ} (lo : 3201161 ≤ m) (hi : m < 3201167) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201161
  · simpa only [same] using at3201161
  · exact False.elim (no_prime_in_gap (start:=3201162) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201167 : List Entry := [⟨2,17,2,10247470160293⟩,⟨3,5,6,10247470161823⟩,⟨11,16,3,10247470160909⟩,⟨27,18,7,10247470159163⟩,⟨2,26,8,10247470040057⟩,⟨3,14,12,10247470140779⟩,⟨11,7,9,10247470160731⟩,⟨27,3,11,10247470153993⟩]
private theorem at3201167 : Packed 3201167 :=
  packed_of_table table3201167 (by decide +kernel) ⟨p10247470160293,p10247470161823,p10247470160909,p10247470159163,p10247470040057,p10247470140779,p10247470160731,p10247470153993,True.intro⟩ (by decide +kernel)

theorem span3201167 {m : ℕ} (lo : 3201167 ≤ m) (hi : m < 3201173) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201167
  · simpa only [same] using at3201167
  · exact False.elim (no_prime_in_gap (start:=3201168) (ds:=[2,433,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201173 : List Entry := [⟨2,10,5,10247508575851⟩,⟨3,9,2,10247508575897⟩,⟨11,15,4,10247508575321⟩,⟨27,11,9,10247508574711⟩,⟨2,7,8,10247508575477⟩,⟨3,17,6,10247508574271⟩,⟨11,20,3,10247508569171⟩,⟨27,21,13,10247508510721⟩]
private theorem at3201173 : Packed 3201173 :=
  packed_of_table table3201173 (by decide +kernel) ⟨p10247508575851,p10247508575897,p10247508575321,p10247508574711,p10247508575477,p10247508574271,p10247508569171,p10247508510721,True.intro⟩ (by decide +kernel)

theorem span3201173 {m : ℕ} (lo : 3201173 ≤ m) (hi : m < 3201179) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201173
  · simpa only [same] using at3201173
  · exact False.elim (no_prime_in_gap (start:=3201174) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201179 : List Entry := [⟨2,19,4,10247546985853⟩,⟨3,6,5,10247546990011⟩,⟨11,10,3,10247546989993⟩,⟨27,9,2,10247546990033⟩,⟨2,17,10,10247546985421⟩,⟨3,11,6,10247546989891⟩,⟨11,18,11,10247546979547⟩,⟨27,15,7,10247546989289⟩]
private theorem at3201179 : Packed 3201179 :=
  packed_of_table table3201179 (by decide +kernel) ⟨p10247546985853,p10247546990011,p10247546989993,p10247546990033,p10247546985421,p10247546989891,p10247546979547,p10247546989289,True.intro⟩ (by decide +kernel)

theorem span3201179 {m : ℕ} (lo : 3201179 ≤ m) (hi : m < 3201181) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201179
  · simpa only [same] using at3201179
  · exact False.elim (no_prime_in_gap (start:=3201180) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201181 : List Entry := [⟨2,2,4,10247559794753⟩,⟨3,11,3,10247559794671⟩,⟨11,9,11,10247559786817⟩,⟨27,7,9,10247559793619⟩,⟨2,8,2,10247559794741⟩,⟨3,6,7,10247559794587⟩,⟨11,24,5,10247559748379⟩,⟨27,17,6,10247559793127⟩]
private theorem at3201181 : Packed 3201181 :=
  packed_of_table table3201181 (by decide +kernel) ⟨p10247559794753,p10247559794671,p10247559786817,p10247559793619,p10247559794741,p10247559794587,p10247559748379,p10247559793127,True.intro⟩ (by decide +kernel)

theorem span3201181 {m : ℕ} (lo : 3201181 ≤ m) (hi : m < 3201197) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201181
  · simpa only [same] using at3201181
  · exact False.elim (no_prime_in_gap (start:=3201182) (ds:=[2,3,2,5,2,11,2,3,2,7,2,67,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
