import AdjacentEightKernel
import Adj3200001X3220000P256
import Adj3200001X3220000P257

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209131 : List Entry := [⟨2,5,4,10298521775149⟩,⟨3,17,9,10298521772411⟩,⟨11,10,6,10298521775053⟩,⟨27,19,3,10298521771003⟩,⟨2,8,2,10298521775141⟩,⟨3,21,10,10298521761193⟩,⟨11,3,8,10298521774729⟩,⟨27,18,11,10298521764683⟩]
private theorem at3209131 : Packed 3209131 :=
  packed_of_table table3209131 (by decide +kernel) ⟨p10298521775149,p10298521772411,p10298521775053,p10298521771003,p10298521775141,p10298521761193,p10298521774729,p10298521764683,True.intro⟩ (by decide +kernel)

theorem span3209131 {m : ℕ} (lo : 3209131 ≤ m) (hi : m < 3209147) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209131
  · simpa only [same] using at3209131
  · exact False.elim (no_prime_in_gap (start:=3209132) (ds:=[2,3,2,5,2,761,2,3,2,13,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209147 : List Entry := [⟨2,2,4,10298624467601⟩,⟨3,11,6,10298624467459⟩,⟨11,9,5,10298624467561⟩,⟨27,19,9,10298624462299⟩,⟨2,7,7,10298624467429⟩,⟨3,14,3,10298624467231⟩,⟨11,15,8,10298624466569⟩,⟨27,21,2,10298624456689⟩]
private theorem at3209147 : Packed 3209147 :=
  packed_of_table table3209147 (by decide +kernel) ⟨p10298624467601,p10298624467459,p10298624467561,p10298624462299,p10298624467429,p10298624467231,p10298624466569,p10298624456689,True.intro⟩ (by decide +kernel)

theorem span3209147 {m : ℕ} (lo : 3209147 ≤ m) (hi : m < 3209161) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209147
  · simpa only [same] using at3209147
  · exact False.elim (no_prime_in_gap (start:=3209148) (ds:=[2,61,2,3,2,73,2,5,2,3,2,257,2]) (by decide +kernel) (by omega) hi prime)

private def table3209161 : List Entry := [⟨2,7,4,10298714323901⟩,⟨3,21,10,10298714309953⟩,⟨11,15,2,10298714323321⟩,⟨27,5,6,10298714323879⟩,⟨2,20,13,10298714262869⟩,⟨3,22,12,10298714285477⟩,⟨11,18,7,10298714321179⟩,⟨27,11,9,10298714322703⟩]
private theorem at3209161 : Packed 3209161 :=
  packed_of_table table3209161 (by decide +kernel) ⟨p10298714323901,p10298714309953,p10298714323321,p10298714323879,p10298714262869,p10298714285477,p10298714321179,p10298714322703,True.intro⟩ (by decide +kernel)

theorem span3209161 {m : ℕ} (lo : 3209161 ≤ m) (hi : m < 3209177) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209161
  · simpa only [same] using at3209161
  · exact False.elim (no_prime_in_gap (start:=3209162) (ds:=[2,3,2,5,2,13,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209177 : List Entry := [⟨2,5,4,10298817017317⟩,⟨3,6,5,10298817017299⟩,⟨11,3,8,10298817016897⟩,⟨27,19,9,10298817012019⟩,⟨2,2,7,10298817017161⟩,⟨3,10,6,10298817017213⟩,⟨11,9,10,10298817014281⟩,⟨27,21,2,10298817006409⟩]
private theorem at3209177 : Packed 3209177 :=
  packed_of_table table3209177 (by decide +kernel) ⟨p10298817017317,p10298817017299,p10298817016897,p10298817012019,p10298817017161,p10298817017213,p10298817014281,p10298817006409,True.intro⟩ (by decide +kernel)

theorem span3209177 {m : ℕ} (lo : 3209177 ≤ m) (hi : m < 3209183) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209177
  · simpa only [same] using at3209177
  · exact False.elim (no_prime_in_gap (start:=3209178) (ds:=[2,1607,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209183 : List Entry := [⟨2,11,4,10298855527393⟩,⟨3,3,7,10298855527321⟩,⟨11,10,6,10298855527381⟩,⟨27,14,9,10298855525983⟩,⟨2,17,5,10298855525869⟩,⟨3,12,8,10298855526907⟩,⟨11,20,3,10298855520731⟩,⟨27,18,2,10298855524931⟩]
private theorem at3209183 : Packed 3209183 :=
  packed_of_table table3209183 (by decide +kernel) ⟨p10298855527393,p10298855527321,p10298855527381,p10298855525983,p10298855525869,p10298855526907,p10298855520731,p10298855524931,True.intro⟩ (by decide +kernel)

theorem span3209183 {m : ℕ} (lo : 3209183 ≤ m) (hi : m < 3209201) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209183
  · simpa only [same] using at3209183
  · exact False.elim (no_prime_in_gap (start:=3209184) (ds:=[2,5,2,3,2,313,2,1259,2,3,2,5,2,1063,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209201 : List Entry := [⟨2,4,2,10298971058399⟩,⟨3,19,6,10298971054159⟩,⟨11,9,7,10298971058209⟩,⟨27,13,3,10298971058191⟩,⟨2,8,5,10298971058357⟩,⟨3,20,12,10298971030903⟩,⟨11,15,13,10298971003513⟩,⟨27,5,9,10298971057267⟩]
private theorem at3209201 : Packed 3209201 :=
  packed_of_table table3209201 (by decide +kernel) ⟨p10298971058399,p10298971054159,p10298971058209,p10298971058191,p10298971058357,p10298971030903,p10298971003513,p10298971057267,True.intro⟩ (by decide +kernel)

theorem span3209201 {m : ℕ} (lo : 3209201 ≤ m) (hi : m < 3209221) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209201
  · simpa only [same] using at3209201
  · exact False.elim (no_prime_in_gap (start:=3209202) (ds:=[2,53,2,3,2,47,2,17,2,3,2,7,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3209221 : List Entry := [⟨2,10,7,10299099426619⟩,⟨3,14,3,10299099426463⟩,⟨11,9,5,10299099426793⟩,⟨27,6,11,10299099418939⟩,⟨2,13,4,10299099426601⟩,⟨3,2,9,10299099425687⟩,⟨11,15,8,10299099425801⟩,⟨27,21,10,10299099412897⟩]
private theorem at3209221 : Packed 3209221 :=
  packed_of_table table3209221 (by decide +kernel) ⟨p10299099426619,p10299099426463,p10299099426793,p10299099418939,p10299099426601,p10299099425687,p10299099425801,p10299099412897,True.intro⟩ (by decide +kernel)

theorem span3209221 {m : ℕ} (lo : 3209221 ≤ m) (hi : m < 3209231) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209221
  · simpa only [same] using at3209221
  · exact False.elim (no_prime_in_gap (start:=3209222) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209231 : List Entry := [⟨2,5,8,10299163610917⟩,⟨3,9,2,10299163611329⟩,⟨11,12,5,10299163611203⟩,⟨27,14,6,10299163610947⟩,⟨2,4,13,10299163557071⟩,⟨3,21,14,10299163458289⟩,⟨11,16,3,10299163610381⟩,⟨27,11,9,10299163610143⟩]
private theorem at3209231 : Packed 3209231 :=
  packed_of_table table3209231 (by decide +kernel) ⟨p10299163610917,p10299163611329,p10299163611203,p10299163610947,p10299163557071,p10299163458289,p10299163610381,p10299163610143,True.intro⟩ (by decide +kernel)

theorem span3209231 {m : ℕ} (lo : 3209231 ≤ m) (hi : m < 3209257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209231
  · simpa only [same] using at3209231
  · exact False.elim (no_prime_in_gap (start:=3209232) (ds:=[2,19,2,3,2,157,2,11,2,3,2,17,2,5,2,3,2,547,2,89,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209257 : List Entry := [⟨2,2,7,10299330491881⟩,⟨3,18,5,10299330489443⟩,⟨11,15,2,10299330491449⟩,⟨27,6,8,10299330491627⟩,⟨2,4,10,10299330489023⟩,⟨3,19,3,10299330487867⟩,⟨11,22,12,10299330453613⟩,⟨27,7,9,10299330490907⟩]
private theorem at3209257 : Packed 3209257 :=
  packed_of_table table3209257 (by decide +kernel) ⟨p10299330491881,p10299330489443,p10299330491449,p10299330491627,p10299330489023,p10299330487867,p10299330453613,p10299330490907,True.intro⟩ (by decide +kernel)

theorem span3209257 {m : ℕ} (lo : 3209257 ≤ m) (hi : m < 3209263) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209257
  · simpa only [same] using at3209257
  · exact False.elim (no_prime_in_gap (start:=3209258) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3209263 : List Entry := [⟨2,17,10,10299368998549⟩,⟨3,9,5,10299369003113⟩,⟨11,15,4,10299369002561⟩,⟨27,10,3,10299369003137⟩,⟨2,4,11,10299368995247⟩,⟨3,18,2,10299369000587⟩,⟨11,20,9,10299368995259⟩,⟨27,5,6,10299369003127⟩]
private theorem at3209263 : Packed 3209263 :=
  packed_of_table table3209263 (by decide +kernel) ⟨p10299368998549,p10299369003113,p10299369002561,p10299369003137,p10299368995247,p10299369000587,p10299368995259,p10299369003127,True.intro⟩ (by decide +kernel)

theorem span3209263 {m : ℕ} (lo : 3209263 ≤ m) (hi : m < 3209267) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209263
  · simpa only [same] using at3209263
  · exact False.elim (no_prime_in_gap (start:=3209264) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
