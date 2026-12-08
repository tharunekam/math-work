import AdjacentEightKernel
import Adj3200001X3220000P296
import Adj3200001X3220000P297

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216139 : List Entry := [⟨2,14,4,10343550066937⟩,⟨3,12,8,10343550066739⟩,⟨11,9,5,10343550067273⟩,⟨27,6,7,10343550067171⟩,⟨2,2,10,10343550064297⟩,⟨3,15,2,10343550066713⟩,⟨11,16,3,10343550066341⟩,⟨27,13,6,10343550067051⟩]
private theorem at3216139 : Packed 3216139 :=
  packed_of_table table3216139 (by decide +kernel) ⟨p10343550066937,p10343550066739,p10343550067273,p10343550067171,p10343550064297,p10343550066713,p10343550066341,p10343550067051,True.intro⟩ (by decide +kernel)

theorem span3216139 {m : ℕ} (lo : 3216139 ≤ m) (hi : m < 3216197) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216139
  · simpa only [same] using at3216139
  · exact False.elim (no_prime_in_gap (start:=3216140) (ds:=[2,3,2,7,2,5,2,3,2,19,2,37,2,3,2,5,2,7,2,3,2,13,2,41,2,3,2,83,2,11,2,3,2,587,2,5,2,3,2,17,2,131,2,3,2,5,2,13,2,3,2,11,2,89,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216197 : List Entry := [⟨2,7,4,10343923142789⟩,⟨3,9,5,10343923142753⟩,⟨11,15,2,10343923142209⟩,⟨27,2,6,10343923142771⟩,⟨2,17,10,10343923138189⟩,⟨3,14,3,10343923142431⟩,⟨11,4,9,10343923141661⟩,⟨27,11,12,10343923122011⟩]
private theorem at3216197 : Packed 3216197 :=
  packed_of_table table3216197 (by decide +kernel) ⟨p10343923142789,p10343923142753,p10343923142209,p10343923142771,p10343923138189,p10343923142431,p10343923141661,p10343923122011,True.intro⟩ (by decide +kernel)

theorem span3216197 {m : ℕ} (lo : 3216197 ≤ m) (hi : m < 3216209) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216197
  · simpa only [same] using at3216197
  · exact False.elim (no_prime_in_gap (start:=3216198) (ds:=[2,7,2,3,2,827,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216209 : List Entry := [⟨2,2,4,10344000331673⟩,⟨3,7,6,10344000331607⟩,⟨11,6,8,10344000331243⟩,⟨27,15,2,10344000331097⟩,⟨2,20,5,10344000324893⟩,⟨3,13,3,10344000331447⟩,⟨11,4,9,10344000330533⟩,⟨27,3,10,10344000328681⟩]
private theorem at3216209 : Packed 3216209 :=
  packed_of_table table3216209 (by decide +kernel) ⟨p10344000331673,p10344000331607,p10344000331243,p10344000331097,p10344000324893,p10344000331447,p10344000330533,p10344000328681,True.intro⟩ (by decide +kernel)

theorem span3216209 {m : ℕ} (lo : 3216209 ≤ m) (hi : m < 3216211) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216209
  · simpa only [same] using at3216209
  · exact False.elim (no_prime_in_gap (start:=3216210) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216211 : List Entry := [⟨2,10,4,10344013196459⟩,⟨3,7,3,10344013196507⟩,⟨11,9,2,10344013196497⟩,⟨27,14,6,10344013196107⟩,⟨2,13,8,10344013195849⟩,⟨3,15,5,10344013195889⟩,⟨11,12,7,10344013196219⟩,⟨27,8,12,10344013175791⟩]
private theorem at3216211 : Packed 3216211 :=
  packed_of_table table3216211 (by decide +kernel) ⟨p10344013196459,p10344013196507,p10344013196497,p10344013196107,p10344013195849,p10344013195889,p10344013196219,p10344013175791,True.intro⟩ (by decide +kernel)

theorem span3216211 {m : ℕ} (lo : 3216211 ≤ m) (hi : m < 3216221) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216211
  · simpa only [same] using at3216211
  · exact False.elim (no_prime_in_gap (start:=3216212) (ds:=[2,3,2,5,2,1559,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216221 : List Entry := [⟨2,10,4,10344077520779⟩,⟨3,18,2,10344077518259⟩,⟨11,9,5,10344077520793⟩,⟨27,17,6,10344077519207⟩,⟨2,16,10,10344077516831⟩,⟨3,21,8,10344077509457⟩,⟨11,4,9,10344077519693⟩,⟨27,23,3,10344077492207⟩]
private theorem at3216221 : Packed 3216221 :=
  packed_of_table table3216221 (by decide +kernel) ⟨p10344077520779,p10344077518259,p10344077520793,p10344077519207,p10344077516831,p10344077509457,p10344077519693,p10344077492207,True.intro⟩ (by decide +kernel)

theorem span3216221 {m : ℕ} (lo : 3216221 ≤ m) (hi : m < 3216233) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216221
  · simpa only [same] using at3216221
  · exact False.elim (no_prime_in_gap (start:=3216222) (ds:=[2,239,2,3,2,7,2,71,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216233 : List Entry := [⟨2,2,7,10344154710121⟩,⟨3,15,5,10344154709657⟩,⟨11,18,4,10344154707707⟩,⟨27,5,6,10344154710247⟩,⟨2,28,14,10344154250351⟩,⟨3,6,10,10344154707259⟩,⟨11,23,9,10344154680487⟩,⟨27,13,12,10344154689347⟩]
private theorem at3216233 : Packed 3216233 :=
  packed_of_table table3216233 (by decide +kernel) ⟨p10344154710121,p10344154709657,p10344154707707,p10344154710247,p10344154250351,p10344154707259,p10344154680487,p10344154689347,True.intro⟩ (by decide +kernel)

theorem span3216233 {m : ℕ} (lo : 3216233 ≤ m) (hi : m < 3216259) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216233
  · simpa only [same] using at3216233
  · exact False.elim (no_prime_in_gap (start:=3216234) (ds:=[2,5,2,3,2,13,2,7,2,3,2,5,2,17,2,3,2,23,2,167,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3216259 : List Entry := [⟨2,10,7,10344321954859⟩,⟨3,12,4,10344321954931⟩,⟨11,15,2,10344321954481⟩,⟨27,2,6,10344321955043⟩,⟨2,13,8,10344321954409⟩,⟨3,5,9,10344321953923⟩,⟨11,23,12,10344321905699⟩,⟨27,14,3,10344321954727⟩]
private theorem at3216259 : Packed 3216259 :=
  packed_of_table table3216259 (by decide +kernel) ⟨p10344321954859,p10344321954931,p10344321954481,p10344321955043,p10344321954409,p10344321953923,p10344321905699,p10344321954727,True.intro⟩ (by decide +kernel)

theorem span3216259 {m : ℕ} (lo : 3216259 ≤ m) (hi : m < 3216277) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216259
  · simpa only [same] using at3216259
  · exact False.elim (no_prime_in_gap (start:=3216260) (ds:=[2,3,2,19,2,5,2,3,2,7,2,43,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216277 : List Entry := [⟨2,4,2,10344437740727⟩,⟨3,6,5,10344437740699⟩,⟨11,13,12,10344437719771⟩,⟨27,2,9,10344437739599⟩,⟨2,10,4,10344437740667⟩,⟨3,9,7,10344437740529⟩,⟨11,23,6,10344437712019⟩,⟨27,19,3,10344437736571⟩]
private theorem at3216277 : Packed 3216277 :=
  packed_of_table table3216277 (by decide +kernel) ⟨p10344437740727,p10344437740699,p10344437719771,p10344437739599,p10344437740667,p10344437740529,p10344437712019,p10344437736571,True.intro⟩ (by decide +kernel)

theorem span3216277 {m : ℕ} (lo : 3216277 ≤ m) (hi : m < 3216287) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216277
  · simpa only [same] using at3216277
  · exact False.elim (no_prime_in_gap (start:=3216278) (ds:=[2,3,2,17,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216287 : List Entry := [⟨2,7,2,10344502066357⟩,⟨3,9,7,10344502066169⟩,⟨11,18,4,10344502063787⟩,⟨27,2,6,10344502066331⟩,⟨2,10,5,10344502066291⟩,⟨3,6,8,10344502065923⟩,⟨11,15,11,10344502057849⟩,⟨27,13,3,10344502066159⟩]
private theorem at3216287 : Packed 3216287 :=
  packed_of_table table3216287 (by decide +kernel) ⟨p10344502066357,p10344502066169,p10344502063787,p10344502066331,p10344502066291,p10344502065923,p10344502057849,p10344502066159,True.intro⟩ (by decide +kernel)

theorem span3216287 {m : ℕ} (lo : 3216287 ≤ m) (hi : m < 3216289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216287
  · simpa only [same] using at3216287
  · exact False.elim (no_prime_in_gap (start:=3216288) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216289 : List Entry := [⟨2,7,4,10344514931501⟩,⟨3,3,8,10344514931081⟩,⟨11,20,6,10344514924703⟩,⟨27,19,9,10344514926211⟩,⟨2,17,5,10344514929901⟩,⟨3,6,10,10344514928491⟩,⟨11,11,12,10344514910707⟩,⟨27,18,11,10344514921043⟩]
private theorem at3216289 : Packed 3216289 :=
  packed_of_table table3216289 (by decide +kernel) ⟨p10344514931501,p10344514931081,p10344514924703,p10344514926211,p10344514929901,p10344514928491,p10344514910707,p10344514921043,True.intro⟩ (by decide +kernel)

theorem span3216289 {m : ℕ} (lo : 3216289 ≤ m) (hi : m < 3216331) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216289
  · simpa only [same] using at3216289
  · exact False.elim (no_prime_in_gap (start:=3216290) (ds:=[2,3,2,1229,2,5,2,3,2,37,2,11,2,3,2,5,2,73,2,3,2,7,2,107,2,3,2,13,2,113,2,3,2,11,2,5,2,3,2,223,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
