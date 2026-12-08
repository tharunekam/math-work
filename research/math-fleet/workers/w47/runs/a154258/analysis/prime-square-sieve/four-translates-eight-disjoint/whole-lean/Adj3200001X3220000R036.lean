import AdjacentEightKernel
import Adj3200001X3220000P234
import Adj3200001X3220000P235

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3205219 : List Entry := [⟨2,17,10,10273428833341⟩,⟨3,12,4,10273428837811⟩,⟨11,8,6,10273428837887⟩,⟨27,15,2,10273428837377⟩,⟨2,20,5,10273428831173⟩,⟨3,9,7,10273428837761⟩,⟨11,16,3,10273428836981⟩,⟨27,11,9,10273428836743⟩]
private theorem at3205219 : Packed 3205219 :=
  packed_of_table table3205219 (by decide +kernel) ⟨p10273428833341,p10273428837811,p10273428837887,p10273428837377,p10273428831173,p10273428837761,p10273428836981,p10273428836743,True.intro⟩ (by decide +kernel)

theorem span3205219 {m : ℕ} (lo : 3205219 ≤ m) (hi : m < 3205253) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205219
  · simpa only [same] using at3205219
  · exact False.elim (no_prime_in_gap (start:=3205220) (ds:=[2,3,2,7,2,5,2,3,2,239,2,17,2,3,2,5,2,7,2,3,2,13,2,19,2,3,2,1429,2,599,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205253 : List Entry := [⟨2,4,5,10273646793983⟩,⟨3,5,3,10273646794003⟩,⟨11,3,8,10273646793577⟩,⟨27,7,6,10273646793959⟩,⟨2,11,4,10273646793913⟩,⟨3,15,2,10273646793401⟩,⟨11,9,10,10273646790961⟩,⟨27,16,12,10273646772313⟩]
private theorem at3205253 : Packed 3205253 :=
  packed_of_table table3205253 (by decide +kernel) ⟨p10273646793983,p10273646794003,p10273646793577,p10273646793959,p10273646793913,p10273646793401,p10273646790961,p10273646772313,True.intro⟩ (by decide +kernel)

theorem span3205253 {m : ℕ} (lo : 3205253 ≤ m) (hi : m < 3205261) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205253
  · simpa only [same] using at3205253
  · exact False.elim (no_prime_in_gap (start:=3205254) (ds:=[2,5,2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)

private def table3205261 : List Entry := [⟨2,10,2,10273698078067⟩,⟨3,7,6,10273698078047⟩,⟨11,3,8,10273698077689⟩,⟨27,5,9,10273698076987⟩,⟨2,2,10,10273698075097⟩,⟨3,6,7,10273698077947⟩,⟨11,17,3,10273698076531⟩,⟨27,21,11,10273698059281⟩]
private theorem at3205261 : Packed 3205261 :=
  packed_of_table table3205261 (by decide +kernel) ⟨p10273698078067,p10273698078047,p10273698077689,p10273698076987,p10273698075097,p10273698077947,p10273698076531,p10273698059281,True.intro⟩ (by decide +kernel)

theorem span3205261 {m : ℕ} (lo : 3205261 ≤ m) (hi : m < 3205289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205261
  · simpa only [same] using at3205261
  · exact False.elim (no_prime_in_gap (start:=3205262) (ds:=[2,3,2,5,2,13,2,3,2,971,2,37,2,3,2,151,2,7,2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205289 : List Entry := [⟨2,11,8,10273877572993⟩,⟨3,6,7,10273877573347⟩,⟨11,15,5,10273877572897⟩,⟨27,7,6,10273877573471⟩,⟨2,8,10,10273877570477⟩,⟨3,5,9,10273877572363⟩,⟨11,18,2,10273877570947⟩,⟨27,19,12,10273877548631⟩]
private theorem at3205289 : Packed 3205289 :=
  packed_of_table table3205289 (by decide +kernel) ⟨p10273877572993,p10273877573347,p10273877572897,p10273877573471,p10273877570477,p10273877572363,p10273877570947,p10273877548631,True.intro⟩ (by decide +kernel)

theorem span3205289 {m : ℕ} (lo : 3205289 ≤ m) (hi : m < 3205291) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205289
  · simpa only [same] using at3205289
  · exact False.elim (no_prime_in_gap (start:=3205290) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3205291 : List Entry := [⟨2,22,4,10273890376963⟩,⟨3,3,10,10273890391657⟩,⟨11,17,12,10273890372359⟩,⟨27,7,6,10273890394631⟩,⟨2,23,7,10273890365857⟩,⟨3,21,8,10273890383297⟩,⟨11,24,11,10273890340403⟩,⟨27,2,9,10273890393551⟩]
private theorem at3205291 : Packed 3205291 :=
  packed_of_table table3205291 (by decide +kernel) ⟨p10273890376963,p10273890391657,p10273890372359,p10273890394631,p10273890365857,p10273890383297,p10273890340403,p10273890393551,True.intro⟩ (by decide +kernel)

theorem span3205291 {m : ℕ} (lo : 3205291 ≤ m) (hi : m < 3205297) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205291
  · simpa only [same] using at3205291
  · exact False.elim (no_prime_in_gap (start:=3205292) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205297 : List Entry := [⟨2,2,4,10273928858201⟩,⟨3,10,6,10273928858093⟩,⟨11,9,5,10273928858161⟩,⟨27,21,2,10273928847289⟩,⟨2,23,8,10273928829113⟩,⟨3,3,7,10273928858041⟩,⟨11,7,9,10273928857051⟩,⟨27,26,3,10273928736839⟩]
private theorem at3205297 : Packed 3205297 :=
  packed_of_table table3205297 (by decide +kernel) ⟨p10273928858201,p10273928858093,p10273928858161,p10273928847289,p10273928829113,p10273928858041,p10273928857051,p10273928736839,True.intro⟩ (by decide +kernel)

theorem span3205297 {m : ℕ} (lo : 3205297 ≤ m) (hi : m < 3205331) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205297
  · simpa only [same] using at3205297
  · exact False.elim (no_prime_in_gap (start:=3205298) (ds:=[2,3,2,11,2,23,2,3,2,7,2,1471,2,3,2,229,2,5,2,3,2,13,2,7,2,3,2,5,2,383,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205331 : List Entry := [⟨2,5,4,10274146819549⟩,⟨3,13,6,10274146819267⟩,⟨11,18,5,10274146816963⟩,⟨27,9,2,10274146819553⟩,⟨2,8,10,10274146816517⟩,⟨3,17,9,10274146816811⟩,⟨11,23,12,10274146770179⟩,⟨27,14,3,10274146819207⟩]
private theorem at3205331 : Packed 3205331 :=
  packed_of_table table3205331 (by decide +kernel) ⟨p10274146819549,p10274146819267,p10274146816963,p10274146819553,p10274146816517,p10274146816811,p10274146770179,p10274146819207,True.intro⟩ (by decide +kernel)

theorem span3205331 {m : ℕ} (lo : 3205331 ≤ m) (hi : m < 3205337) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205331
  · simpa only [same] using at3205331
  · exact False.elim (no_prime_in_gap (start:=3205332) (ds:=[2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205337 : List Entry := [⟨2,13,8,10274185282897⟩,⟨3,10,3,10274185283513⟩,⟨11,24,11,10274185229291⟩,⟨27,12,4,10274185283443⟩,⟨2,17,2,10274185281973⟩,⟨3,21,5,10274185272601⟩,⟨11,9,14,10274185141417⟩,⟨27,11,15,10274184911407⟩]
private theorem at3205337 : Packed 3205337 :=
  packed_of_table table3205337 (by decide +kernel) ⟨p10274185282897,p10274185283513,p10274185229291,p10274185283443,p10274185281973,p10274185272601,p10274185141417,p10274184911407,True.intro⟩ (by decide +kernel)

theorem span3205337 {m : ℕ} (lo : 3205337 ≤ m) (hi : m < 3205351) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205337
  · simpa only [same] using at3205337
  · exact False.elim (no_prime_in_gap (start:=3205338) (ds:=[2,41,2,3,2,727,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205351 : List Entry := [⟨2,8,5,10274275033157⟩,⟨3,6,7,10274275033027⟩,⟨11,10,3,10274275033153⟩,⟨27,17,6,10274275031567⟩,⟨2,5,8,10274275032757⟩,⟨3,3,10,10274275030177⟩,⟨11,15,2,10274275032601⟩,⟨27,21,4,10274275022273⟩]
private theorem at3205351 : Packed 3205351 :=
  packed_of_table table3205351 (by decide +kernel) ⟨p10274275033157,p10274275033027,p10274275033153,p10274275031567,p10274275032757,p10274275030177,p10274275032601,p10274275022273,True.intro⟩ (by decide +kernel)

theorem span3205351 {m : ℕ} (lo : 3205351 ≤ m) (hi : m < 3205361) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205351
  · simpa only [same] using at3205351
  · exact False.elim (no_prime_in_gap (start:=3205352) (ds:=[2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205361 : List Entry := [⟨2,2,4,10274339140313⟩,⟨3,6,5,10274339140291⟩,⟨11,17,3,10274339138731⟩,⟨27,5,6,10274339140279⟩,⟨2,7,2,10274339140309⟩,⟨3,15,10,10274339136689⟩,⟨11,24,11,10274339086043⟩,⟨27,21,7,10274339129233⟩]
private theorem at3205361 : Packed 3205361 :=
  packed_of_table table3205361 (by decide +kernel) ⟨p10274339140313,p10274339140291,p10274339138731,p10274339140279,p10274339140309,p10274339136689,p10274339086043,p10274339129233,True.intro⟩ (by decide +kernel)

theorem span3205361 {m : ℕ} (lo : 3205361 ≤ m) (hi : m < 3205373) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205361
  · simpa only [same] using at3205361
  · exact False.elim (no_prime_in_gap (start:=3205362) (ds:=[2,7,2,3,2,11,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
