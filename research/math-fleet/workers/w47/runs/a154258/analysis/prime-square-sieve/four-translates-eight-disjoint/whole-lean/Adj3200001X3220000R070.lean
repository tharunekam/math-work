import AdjacentEightKernel
import Adj3200001X3220000P262
import Adj3200001X3220000P263

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210199 : List Entry := [⟨2,8,7,10305377619413⟩,⟨3,6,4,10305377619587⟩,⟨11,10,3,10305377619553⟩,⟨27,17,6,10305377617967⟩,⟨2,20,2,10305377612837⟩,⟨3,5,9,10305377618443⟩,⟨11,12,5,10305377619443⟩,⟨27,3,10,10305377616601⟩]
private theorem at3210199 : Packed 3210199 :=
  packed_of_table table3210199 (by decide +kernel) ⟨p10305377619413,p10305377619587,p10305377619553,p10305377617967,p10305377612837,p10305377618443,p10305377619443,p10305377616601,True.intro⟩ (by decide +kernel)

theorem span3210199 {m : ℕ} (lo : 3210199 ≤ m) (hi : m < 3210203) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210199
  · simpa only [same] using at3210199
  · exact False.elim (no_prime_in_gap (start:=3210200) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210203 : List Entry := [⟨2,8,7,10305403301021⟩,⟨3,3,8,10305403300769⟩,⟨11,16,6,10305403300169⟩,⟨27,21,2,10305403290289⟩,⟨2,25,5,10305403226161⟩,⟨3,19,3,10305403297027⟩,⟨11,4,9,10305403300061⟩,⟨27,15,14,10305403158497⟩]
private theorem at3210203 : Packed 3210203 :=
  packed_of_table table3210203 (by decide +kernel) ⟨p10305403301021,p10305403300769,p10305403300169,p10305403290289,p10305403226161,p10305403297027,p10305403300061,p10305403158497,True.intro⟩ (by decide +kernel)

theorem span3210203 {m : ℕ} (lo : 3210203 ≤ m) (hi : m < 3210209) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210203
  · simpa only [same] using at3210203
  · exact False.elim (no_prime_in_gap (start:=3210204) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210209 : List Entry := [⟨2,4,2,10305441823679⟩,⟨3,2,6,10305441823619⟩,⟨11,9,8,10305441823217⟩,⟨27,19,3,10305441819523⟩,⟨2,7,4,10305441823661⟩,⟨3,17,9,10305441820931⟩,⟨11,15,7,10305441822913⟩,⟨27,21,5,10305441812737⟩]
private theorem at3210209 : Packed 3210209 :=
  packed_of_table table3210209 (by decide +kernel) ⟨p10305441823679,p10305441823619,p10305441823217,p10305441819523,p10305441823661,p10305441820931,p10305441822913,p10305441812737,True.intro⟩ (by decide +kernel)

theorem span3210209 {m : ℕ} (lo : 3210209 ≤ m) (hi : m < 3210211) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210209
  · simpa only [same] using at3210209
  · exact False.elim (no_prime_in_gap (start:=3210210) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3210211 : List Entry := [⟨2,8,2,10305454664501⟩,⟨3,3,8,10305454664081⟩,⟨11,9,4,10305454664489⟩,⟨27,13,6,10305454664251⟩,⟨2,7,7,10305454664341⟩,⟨3,2,9,10305454663367⟩,⟨11,16,3,10305454663541⟩,⟨27,15,5,10305454663913⟩]
private theorem at3210211 : Packed 3210211 :=
  packed_of_table table3210211 (by decide +kernel) ⟨p10305454664501,p10305454664081,p10305454664489,p10305454664251,p10305454664341,p10305454663367,p10305454663541,p10305454663913,True.intro⟩ (by decide +kernel)

theorem span3210211 {m : ℕ} (lo : 3210211 ≤ m) (hi : m < 3210223) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210211
  · simpa only [same] using at3210211
  · exact False.elim (no_prime_in_gap (start:=3210212) (ds:=[2,3,2,5,2,113,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3210223 : List Entry := [⟨2,7,4,10305531709709⟩,⟨3,18,2,10305531707147⟩,⟨11,4,6,10305531709673⟩,⟨27,9,7,10305531709553⟩,⟨2,19,8,10305531705109⟩,⟨3,15,10,10305531706097⟩,⟨11,2,9,10305531708583⟩,⟨27,22,3,10305531692041⟩]
private theorem at3210223 : Packed 3210223 :=
  packed_of_table table3210223 (by decide +kernel) ⟨p10305531709709,p10305531707147,p10305531709673,p10305531709553,p10305531705109,p10305531706097,p10305531708583,p10305531692041,True.intro⟩ (by decide +kernel)

theorem span3210223 {m : ℕ} (lo : 3210223 ≤ m) (hi : m < 3210227) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210223
  · simpa only [same] using at3210223
  · exact False.elim (no_prime_in_gap (start:=3210224) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210227 : List Entry := [⟨2,4,2,10305557391527⟩,⟨3,5,6,10305557391463⟩,⟨11,3,8,10305557391097⟩,⟨27,19,9,10305557386219⟩,⟨2,7,4,10305557391509⟩,⟨3,21,10,10305557377561⟩,⟨11,24,5,10305557345147⟩,⟨27,22,3,10305557373841⟩]
private theorem at3210227 : Packed 3210227 :=
  packed_of_table table3210227 (by decide +kernel) ⟨p10305557391527,p10305557391463,p10305557391097,p10305557386219,p10305557391509,p10305557377561,p10305557345147,p10305557373841,True.intro⟩ (by decide +kernel)

theorem span3210227 {m : ℕ} (lo : 3210227 ≤ m) (hi : m < 3210239) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210227
  · simpa only [same] using at3210227
  · exact False.elim (no_prime_in_gap (start:=3210228) (ds:=[2,11,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210239 : List Entry := [⟨2,7,7,10305634436941⟩,⟨3,6,4,10305634437107⟩,⟨11,9,5,10305634437073⟩,⟨27,10,6,10305634437029⟩,⟨2,8,10,10305634434077⟩,⟨3,14,3,10305634436743⟩,⟨11,4,9,10305634435973⟩,⟨27,12,8,10305634436563⟩]
private theorem at3210239 : Packed 3210239 :=
  packed_of_table table3210239 (by decide +kernel) ⟨p10305634436941,p10305634437107,p10305634437073,p10305634437029,p10305634434077,p10305634436743,p10305634435973,p10305634436563,True.intro⟩ (by decide +kernel)

theorem span3210239 {m : ℕ} (lo : 3210239 ≤ m) (hi : m < 3210253) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210239
  · simpa only [same] using at3210239
  · exact False.elim (no_prime_in_gap (start:=3210240) (ds:=[2,47,2,3,2,5,2,61,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3210253 : List Entry := [⟨2,5,4,10305724323997⟩,⟨3,15,7,10305724323233⟩,⟨11,3,8,10305724323577⟩,⟨27,6,5,10305724324003⟩,⟨2,7,10,10305724320973⟩,⟨3,13,9,10305724322623⟩,⟨11,16,3,10305724323029⟩,⟨27,2,6,10305724323971⟩]
private theorem at3210253 : Packed 3210253 :=
  packed_of_table table3210253 (by decide +kernel) ⟨p10305724323997,p10305724323233,p10305724323577,p10305724324003,p10305724320973,p10305724322623,p10305724323029,p10305724323971,True.intro⟩ (by decide +kernel)

theorem span3210253 {m : ℕ} (lo : 3210253 ≤ m) (hi : m < 3210257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210253
  · simpa only [same] using at3210253
  · exact False.elim (no_prime_in_gap (start:=3210254) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210257 : List Entry := [⟨2,10,4,10305750005987⟩,⟨3,9,2,10305750006017⟩,⟨11,7,6,10305750005983⟩,⟨27,13,3,10305750005839⟩,⟨2,14,8,10305750005233⟩,⟨3,11,9,10305750004807⟩,⟨11,24,5,10305749959667⟩,⟨27,15,10,10305750002441⟩]
private theorem at3210257 : Packed 3210257 :=
  packed_of_table table3210257 (by decide +kernel) ⟨p10305750005987,p10305750006017,p10305750005983,p10305750005839,p10305750005233,p10305750004807,p10305749959667,p10305750002441,True.intro⟩ (by decide +kernel)

theorem span3210257 {m : ℕ} (lo : 3210257 ≤ m) (hi : m < 3210283) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210257
  · simpa only [same] using at3210257
  · exact False.elim (no_prime_in_gap (start:=3210258) (ds:=[2,13,2,3,2,7,2,5,2,3,2,773,2,23,2,3,2,5,2,7,2,3,2,613,2]) (by decide +kernel) (by omega) hi prime)

private def table3210283 : List Entry := [⟨2,11,4,10305916939993⟩,⟨3,9,2,10305916940057⟩,⟨11,8,9,10305916938923⟩,⟨27,2,6,10305916940051⟩,⟨2,22,8,10305916921939⟩,⟨3,3,7,10305916939921⟩,⟨11,13,12,10305916919131⟩,⟨27,6,10,10305916937083⟩]
private theorem at3210283 : Packed 3210283 :=
  packed_of_table table3210283 (by decide +kernel) ⟨p10305916939993,p10305916940057,p10305916938923,p10305916940051,p10305916921939,p10305916939921,p10305916919131,p10305916937083,True.intro⟩ (by decide +kernel)

theorem span3210283 {m : ℕ} (lo : 3210283 ≤ m) (hi : m < 3210287) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210283
  · simpa only [same] using at3210283
  · exact False.elim (no_prime_in_gap (start:=3210284) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
