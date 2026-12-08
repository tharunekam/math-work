import AdjacentEightKernel
import Adj3200001X3220000P217
import Adj3200001X3220000P218

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202183 : List Entry := [⟨2,10,7,10253975965267⟩,⟨3,5,3,10253975965483⟩,⟨11,18,5,10253975962891⟩,⟨27,12,8,10253975964931⟩,⟨2,13,4,10253975965249⟩,⟨3,3,11,10253975957569⟩,⟨11,9,10,10253975962441⟩,⟨27,7,9,10253975964347⟩]
private theorem at3202183 : Packed 3202183 :=
  packed_of_table table3202183 (by decide +kernel) ⟨p10253975965267,p10253975965483,p10253975962891,p10253975964931,p10253975965249,p10253975957569,p10253975962441,p10253975964347,True.intro⟩ (by decide +kernel)

theorem span3202183 {m : ℕ} (lo : 3202183 ≤ m) (hi : m < 3202187) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202183
  · simpa only [same] using at3202183
  · exact False.elim (no_prime_in_gap (start:=3202184) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202187 : List Entry := [⟨2,4,2,10254001582967⟩,⟨3,3,4,10254001582961⟩,⟨11,9,5,10254001582921⟩,⟨27,5,6,10254001582927⟩,⟨2,7,13,10254001528669⟩,⟨3,25,3,10254001507943⟩,⟨11,26,9,10254001460431⟩,⟨27,6,7,10254001582819⟩]
private theorem at3202187 : Packed 3202187 :=
  packed_of_table table3202187 (by decide +kernel) ⟨p10254001582967,p10254001582961,p10254001582921,p10254001582927,p10254001528669,p10254001507943,p10254001460431,p10254001582819,True.intro⟩ (by decide +kernel)

theorem span3202187 {m : ℕ} (lo : 3202187 ≤ m) (hi : m < 3202201) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202187
  · simpa only [same] using at3202187
  · exact False.elim (no_prime_in_gap (start:=3202188) (ds:=[2,107,2,3,2,557,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3202201 : List Entry := [⟨2,4,2,10254091244399⟩,⟨3,11,3,10254091244311⟩,⟨11,15,5,10254091243777⟩,⟨27,18,10,10254091238819⟩,⟨2,5,4,10254091244389⟩,⟨3,12,8,10254091243819⟩,⟨11,17,9,10254091241659⟩,⟨27,8,12,10254091223671⟩]
private theorem at3202201 : Packed 3202201 :=
  packed_of_table table3202201 (by decide +kernel) ⟨p10254091244399,p10254091244311,p10254091243777,p10254091238819,p10254091244389,p10254091243819,p10254091241659,p10254091223671,True.intro⟩ (by decide +kernel)

theorem span3202201 {m : ℕ} (lo : 3202201 ≤ m) (hi : m < 3202217) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202201
  · simpa only [same] using at3202201
  · exact False.elim (no_prime_in_gap (start:=3202202) (ds:=[2,3,2,5,2,31,2,3,2,1447,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202217 : List Entry := [⟨2,11,4,10254193714993⟩,⟨3,9,2,10254193715057⟩,⟨11,10,3,10254193715041⟩,⟨27,7,6,10254193715039⟩,⟨2,25,7,10254193639897⟩,⟨3,5,9,10254193713931⟩,⟨11,6,8,10254193714651⟩,⟨27,19,12,10254193690199⟩]
private theorem at3202217 : Packed 3202217 :=
  packed_of_table table3202217 (by decide +kernel) ⟨p10254193714993,p10254193715057,p10254193715041,p10254193715039,p10254193639897,p10254193713931,p10254193714651,p10254193690199,True.intro⟩ (by decide +kernel)

theorem span3202217 {m : ℕ} (lo : 3202217 ≤ m) (hi : m < 3202229) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202217
  · simpa only [same] using at3202217
  · exact False.elim (no_prime_in_gap (start:=3202218) (ds:=[2,467,2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202229 : List Entry := [⟨2,5,4,10254270568429⟩,⟨3,3,5,10254270568417⟩,⟨11,4,9,10254270567293⟩,⟨27,2,6,10254270568403⟩,⟨2,10,7,10254270568219⟩,⟨3,13,3,10254270568207⟩,⟨11,11,12,10254270547627⟩,⟨27,12,8,10254270567883⟩]
private theorem at3202229 : Packed 3202229 :=
  packed_of_table table3202229 (by decide +kernel) ⟨p10254270568429,p10254270568417,p10254270567293,p10254270568403,p10254270568219,p10254270568207,p10254270547627,p10254270567883,True.intro⟩ (by decide +kernel)

theorem span3202229 {m : ℕ} (lo : 3202229 ≤ m) (hi : m < 3202231) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202229
  · simpa only [same] using at3202229
  · exact False.elim (no_prime_in_gap (start:=3202230) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202231 : List Entry := [⟨2,2,7,10254283377193⟩,⟨3,7,6,10254283377287⟩,⟨11,9,5,10254283377313⟩,⟨27,14,3,10254283377007⟩,⟨2,4,13,10254283323071⟩,⟨3,12,4,10254283377211⟩,⟨11,15,8,10254283376321⟩,⟨27,6,11,10254283369459⟩]
private theorem at3202231 : Packed 3202231 :=
  packed_of_table table3202231 (by decide +kernel) ⟨p10254283377193,p10254283377287,p10254283377313,p10254283377007,p10254283323071,p10254283377211,p10254283376321,p10254283369459,True.intro⟩ (by decide +kernel)

theorem span3202231 {m : ℕ} (lo : 3202231 ≤ m) (hi : m < 3202237) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202231
  · simpa only [same] using at3202231
  · exact False.elim (no_prime_in_gap (start:=3202232) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3202237 : List Entry := [⟨2,5,4,10254321804157⟩,⟨3,11,3,10254321804079⟩,⟨11,14,12,10254321783067⟩,⟨27,6,7,10254321804019⟩,⟨2,8,2,10254321804149⟩,⟨3,18,10,10254321798563⟩,⟨11,24,5,10254321757787⟩,⟨27,13,6,10254321803899⟩]
private theorem at3202237 : Packed 3202237 :=
  packed_of_table table3202237 (by decide +kernel) ⟨p10254321804157,p10254321804079,p10254321783067,p10254321804019,p10254321804149,p10254321798563,p10254321757787,p10254321803899,True.intro⟩ (by decide +kernel)

theorem span3202237 {m : ℕ} (lo : 3202237 ≤ m) (hi : m < 3202247) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202237
  · simpa only [same] using at3202237
  · exact False.elim (no_prime_in_gap (start:=3202238) (ds:=[2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202247 : List Entry := [⟨2,4,5,10254385848983⟩,⟨3,11,9,10254385847767⟩,⟨11,10,6,10254385848901⟩,⟨27,18,2,10254385846451⟩,⟨2,7,8,10254385848557⟩,⟨3,17,3,10254385847411⟩,⟨11,9,10,10254385845961⟩,⟨27,21,7,10254385837921⟩]
private theorem at3202247 : Packed 3202247 :=
  packed_of_table table3202247 (by decide +kernel) ⟨p10254385848983,p10254385847767,p10254385848901,p10254385846451,p10254385848557,p10254385847411,p10254385845961,p10254385837921,True.intro⟩ (by decide +kernel)

theorem span3202247 {m : ℕ} (lo : 3202247 ≤ m) (hi : m < 3202249) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202247
  · simpa only [same] using at3202247
  · exact False.elim (no_prime_in_gap (start:=3202248) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202249 : List Entry := [⟨2,7,8,10254398657549⟩,⟨3,14,3,10254398657623⟩,⟨11,15,7,10254398657233⟩,⟨27,2,6,10254398657963⟩,⟨2,17,10,10254398653381⟩,⟨3,21,4,10254398647049⟩,⟨11,5,12,10254398637271⟩,⟨27,11,9,10254398656783⟩]
private theorem at3202249 : Packed 3202249 :=
  packed_of_table table3202249 (by decide +kernel) ⟨p10254398657549,p10254398657623,p10254398657233,p10254398657963,p10254398653381,p10254398647049,p10254398637271,p10254398656783,True.intro⟩ (by decide +kernel)

theorem span3202249 {m : ℕ} (lo : 3202249 ≤ m) (hi : m < 3202259) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202249
  · simpa only [same] using at3202249
  · exact False.elim (no_prime_in_gap (start:=3202250) (ds:=[2,3,2,43,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202259 : List Entry := [⟨2,10,5,10254462703003⟩,⟨3,9,2,10254462703049⟩,⟨11,8,6,10254462703007⟩,⟨27,6,7,10254462702931⟩,⟨2,5,8,10254462702637⟩,⟨3,19,9,10254462697747⟩,⟨11,16,3,10254462702101⟩,⟨27,21,11,10254462684241⟩]
private theorem at3202259 : Packed 3202259 :=
  packed_of_table table3202259 (by decide +kernel) ⟨p10254462703003,p10254462703049,p10254462703007,p10254462702931,p10254462702637,p10254462697747,p10254462702101,p10254462684241,True.intro⟩ (by decide +kernel)

theorem span3202259 {m : ℕ} (lo : 3202259 ≤ m) (hi : m < 3202271) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202259
  · simpa only [same] using at3202259
  · exact False.elim (no_prime_in_gap (start:=3202260) (ds:=[2,97,2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
