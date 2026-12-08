import AdjacentEightKernel
import Adj3200001X3220000P269
import Adj3200001X3220000P270

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211303 : List Entry := [⟨2,5,4,10312466957797⟩,⟨3,3,8,10312466957369⟩,⟨11,15,2,10312466957209⟩,⟨27,11,3,10312466957743⟩,⟨2,10,7,10312466957587⟩,⟨3,9,11,10312466949857⟩,⟨11,12,10,10312466954651⟩,⟨27,17,9,10312466955083⟩]
private theorem at3211303 : Packed 3211303 :=
  packed_of_table table3211303 (by decide +kernel) ⟨p10312466957797,p10312466957369,p10312466957209,p10312466957743,p10312466957587,p10312466949857,p10312466954651,p10312466955083,True.intro⟩ (by decide +kernel)

theorem span3211303 {m : ℕ} (lo : 3211303 ≤ m) (hi : m < 3211309) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211303
  · simpa only [same] using at3211303
  · exact False.elim (no_prime_in_gap (start:=3211304) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3211309 : List Entry := [⟨2,10,2,10312505493427⟩,⟨3,17,6,10312505491823⟩,⟨11,15,5,10312505492857⟩,⟨27,7,9,10312505492339⟩,⟨2,2,7,10312505493313⟩,⟨3,21,13,10312505428249⟩,⟨11,16,3,10312505492501⟩,⟨27,3,10,10312505490481⟩]
private theorem at3211309 : Packed 3211309 :=
  packed_of_table table3211309 (by decide +kernel) ⟨p10312505493427,p10312505491823,p10312505492857,p10312505492339,p10312505493313,p10312505428249,p10312505492501,p10312505490481,True.intro⟩ (by decide +kernel)

theorem span3211309 {m : ℕ} (lo : 3211309 ≤ m) (hi : m < 3211319) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211309
  · simpa only [same] using at3211309
  · exact False.elim (no_prime_in_gap (start:=3211310) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211319 : List Entry := [⟨2,7,7,10312569719581⟩,⟨3,18,2,10312569717179⟩,⟨11,12,5,10312569719603⟩,⟨27,10,3,10312569719729⟩,⟨2,13,4,10312569719521⟩,⟨3,5,12,10312569699023⟩,⟨11,9,8,10312569719297⟩,⟨27,2,9,10312569718631⟩]
private theorem at3211319 : Packed 3211319 :=
  packed_of_table table3211319 (by decide +kernel) ⟨p10312569719581,p10312569717179,p10312569719603,p10312569719729,p10312569719521,p10312569699023,p10312569719297,p10312569718631,True.intro⟩ (by decide +kernel)

theorem span3211319 {m : ℕ} (lo : 3211319 ≤ m) (hi : m < 3211331) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211319
  · simpa only [same] using at3211319
  · exact False.elim (no_prime_in_gap (start:=3211320) (ds:=[2,31,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211331 : List Entry := [⟨2,2,4,10312646791553⟩,⟨3,3,7,10312646791393⟩,⟨11,20,9,10312646783651⟩,⟨27,14,3,10312646791207⟩,⟨2,8,2,10312646791541⟩,⟨3,6,10,10312646788531⟩,⟨11,24,5,10312646745179⟩,⟨27,9,11,10312646783633⟩]
private theorem at3211331 : Packed 3211331 :=
  packed_of_table table3211331 (by decide +kernel) ⟨p10312646791553,p10312646791393,p10312646783651,p10312646791207,p10312646791541,p10312646788531,p10312646745179,p10312646783633,True.intro⟩ (by decide +kernel)

theorem span3211331 {m : ℕ} (lo : 3211331 ≤ m) (hi : m < 3211357) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211331
  · simpa only [same] using at3211331
  · exact False.elim (no_prime_in_gap (start:=3211332) (ds:=[2,397,2,3,2,997,2,457,2,3,2,73,2,5,2,3,2,1283,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211357 : List Entry := [⟨2,4,5,10312813781423⟩,⟨3,5,6,10312813781383⟩,⟨11,9,10,10312813778401⟩,⟨27,15,7,10312813780697⟩,⟨2,2,8,10312813781009⟩,⟨3,12,4,10312813781299⟩,⟨11,20,3,10312813774691⟩,⟨27,7,9,10312813780307⟩]
private theorem at3211357 : Packed 3211357 :=
  packed_of_table table3211357 (by decide +kernel) ⟨p10312813781423,p10312813781383,p10312813778401,p10312813780697,p10312813781009,p10312813781299,p10312813774691,p10312813780307,True.intro⟩ (by decide +kernel)

theorem span3211357 {m : ℕ} (lo : 3211357 ≤ m) (hi : m < 3211363) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211357
  · simpa only [same] using at3211357
  · exact False.elim (no_prime_in_gap (start:=3211358) (ds:=[2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3211363 : List Entry := [⟨2,4,5,10312852317743⟩,⟨3,7,9,10312852316603⟩,⟨11,9,7,10312852317577⟩,⟨27,21,2,10312852306849⟩,⟨2,17,10,10312852313149⟩,⟨3,3,11,10312852309849⟩,⟨11,15,4,10312852317161⟩,⟨27,22,6,10312852300021⟩]
private theorem at3211363 : Packed 3211363 :=
  packed_of_table table3211363 (by decide +kernel) ⟨p10312852317743,p10312852316603,p10312852317577,p10312852306849,p10312852313149,p10312852309849,p10312852317161,p10312852300021,True.intro⟩ (by decide +kernel)

theorem span3211363 {m : ℕ} (lo : 3211363 ≤ m) (hi : m < 3211367) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211363
  · simpa only [same] using at3211363
  · exact False.elim (no_prime_in_gap (start:=3211364) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211367 : List Entry := [⟨2,4,2,10312878008687⟩,⟨3,15,5,10312878008057⟩,⟨11,16,3,10312878007709⟩,⟨27,2,6,10312878008651⟩,⟨2,10,13,10312877954347⟩,⟨3,13,9,10312878007303⟩,⟨11,22,12,10312877970253⟩,⟨27,9,10,10312878005657⟩]
private theorem at3211367 : Packed 3211367 :=
  packed_of_table table3211367 (by decide +kernel) ⟨p10312878008687,p10312878008057,p10312878007709,p10312878008651,p10312877954347,p10312878007303,p10312877970253,p10312878005657,True.intro⟩ (by decide +kernel)

theorem span3211367 {m : ℕ} (lo : 3211367 ≤ m) (hi : m < 3211393) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211367
  · simpa only [same] using at3211367
  · exact False.elim (no_prime_in_gap (start:=3211368) (ds:=[2,7,2,3,2,11,2,5,2,3,2,97,2,431,2,3,2,5,2,89,2,3,2,107,2]) (by decide +kernel) (by omega) hi prime)

private def table3211393 : List Entry := [⟨2,7,4,10313045000429⟩,⟨3,9,5,10313045000393⟩,⟨11,2,9,10313044999303⟩,⟨27,21,2,10313044989529⟩,⟨2,11,8,10313044999921⟩,⟨3,25,3,10313044925423⟩,⟨11,18,7,10313044997707⟩,⟨27,26,6,10313044879019⟩]
private theorem at3211393 : Packed 3211393 :=
  packed_of_table table3211393 (by decide +kernel) ⟨p10313045000429,p10313045000393,p10313044999303,p10313044989529,p10313044999921,p10313044925423,p10313044997707,p10313044879019,True.intro⟩ (by decide +kernel)

theorem span3211393 {m : ℕ} (lo : 3211393 ≤ m) (hi : m < 3211409) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211393
  · simpa only [same] using at3211393
  · exact False.elim (no_prime_in_gap (start:=3211394) (ds:=[2,3,2,7,2,19,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211409 : List Entry := [⟨2,10,2,10313147765227⟩,⟨3,6,4,10313147765267⟩,⟨11,12,7,10313147764979⟩,⟨27,13,3,10313147765071⟩,⟨2,17,10,10313147760661⟩,⟨3,11,6,10313147765131⟩,⟨11,9,8,10313147764817⟩,⟨27,5,9,10313147764147⟩]
private theorem at3211409 : Packed 3211409 :=
  packed_of_table table3211409 (by decide +kernel) ⟨p10313147765227,p10313147765267,p10313147764979,p10313147765071,p10313147760661,p10313147765131,p10313147764817,p10313147764147,True.intro⟩ (by decide +kernel)

theorem span3211409 {m : ℕ} (lo : 3211409 ≤ m) (hi : m < 3211427) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211409
  · simpa only [same] using at3211409
  · exact False.elim (no_prime_in_gap (start:=3211410) (ds:=[2,7,2,3,2,5,2,11,2,3,2,23,2,223,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211427 : List Entry := [⟨2,4,5,10313263376303⟩,⟨3,5,6,10313263376263⟩,⟨11,2,9,10313263375183⟩,⟨27,19,3,10313263372171⟩,⟨2,8,11,10313263368389⟩,⟨3,15,7,10313263375553⟩,⟨11,18,4,10313263373747⟩,⟨27,27,10,10313263176913⟩]
private theorem at3211427 : Packed 3211427 :=
  packed_of_table table3211427 (by decide +kernel) ⟨p10313263376303,p10313263376263,p10313263375183,p10313263372171,p10313263368389,p10313263375553,p10313263373747,p10313263176913,True.intro⟩ (by decide +kernel)

theorem span3211427 {m : ℕ} (lo : 3211427 ≤ m) (hi : m < 3211433) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211427
  · simpa only [same] using at3211427
  · exact False.elim (no_prime_in_gap (start:=3211428) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
