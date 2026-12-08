import AdjacentEightKernel
import Adj3200001X3220000P314
import Adj3200001X3220000P315

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219301 : List Entry := [⟨2,7,7,10363898928421⟩,⟨3,3,5,10363898928577⟩,⟨11,9,4,10363898928569⟩,⟨27,2,6,10363898928563⟩,⟨2,20,11,10363898913917⟩,⟨3,15,10,10363898924969⟩,⟨11,16,3,10363898927621⟩,⟨27,12,8,10363898928043⟩]
private theorem at3219301 : Packed 3219301 :=
  packed_of_table table3219301 (by decide +kernel) ⟨p10363898928421,p10363898928577,p10363898928569,p10363898928563,p10363898913917,p10363898924969,p10363898927621,p10363898928043,True.intro⟩ (by decide +kernel)

theorem span3219301 {m : ℕ} (lo : 3219301 ≤ m) (hi : m < 3219311) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219301
  · simpa only [same] using at3219301
  · exact False.elim (no_prime_in_gap (start:=3219302) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219311 : List Entry := [⟨2,7,4,10363963314701⟩,⟨3,2,6,10363963314659⟩,⟨11,12,5,10363963314563⟩,⟨27,15,2,10363963314137⟩,⟨2,16,7,10363963313567⟩,⟨3,11,3,10363963314631⟩,⟨11,17,9,10363963311979⟩,⟨27,21,8,10363963303361⟩]
private theorem at3219311 : Packed 3219311 :=
  packed_of_table table3219311 (by decide +kernel) ⟨p10363963314701,p10363963314659,p10363963314563,p10363963314137,p10363963313567,p10363963314631,p10363963311979,p10363963303361,True.intro⟩ (by decide +kernel)

theorem span3219311 {m : ℕ} (lo : 3219311 ≤ m) (hi : m < 3219331) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219311
  · simpa only [same] using at3219311
  · exact False.elim (no_prime_in_gap (start:=3219312) (ds:=[2,997,2,3,2,1277,2,29,2,3,2,127,2,5,2,3,2,79,2]) (by decide +kernel) (by omega) hi prime)

private def table3219331 : List Entry := [⟨2,2,4,10364092087553⟩,⟨3,14,6,10364092087123⟩,⟨11,18,10,10364092081963⟩,⟨27,13,3,10364092087351⟩,⟨2,10,7,10364092087339⟩,⟨3,12,8,10364092086979⟩,⟨11,9,11,10364092079617⟩,⟨27,5,9,10364092086427⟩]
private theorem at3219331 : Packed 3219331 :=
  packed_of_table table3219331 (by decide +kernel) ⟨p10364092087553,p10364092087123,p10364092081963,p10364092087351,p10364092087339,p10364092086979,p10364092079617,p10364092086427,True.intro⟩ (by decide +kernel)

theorem span3219331 {m : ℕ} (lo : 3219331 ≤ m) (hi : m < 3219343) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219331
  · simpa only [same] using at3219331
  · exact False.elim (no_prime_in_gap (start:=3219332) (ds:=[2,3,2,5,2,11,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3219343 : List Entry := [⟨2,5,4,10364169351637⟩,⟨3,9,2,10364169351617⟩,⟨11,4,6,10364169351593⟩,⟨27,11,3,10364169351583⟩,⟨2,8,7,10364169351461⟩,⟨3,13,9,10364169350263⟩,⟨11,17,15,10364168977963⟩,⟨27,3,8,10364169351233⟩]
private theorem at3219343 : Packed 3219343 :=
  packed_of_table table3219343 (by decide +kernel) ⟨p10364169351637,p10364169351617,p10364169351593,p10364169351583,p10364169351461,p10364169350263,p10364168977963,p10364169351233,True.intro⟩ (by decide +kernel)

theorem span3219343 {m : ℕ} (lo : 3219343 ≤ m) (hi : m < 3219371) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219343
  · simpa only [same] using at3219343
  · exact False.elim (no_prime_in_gap (start:=3219344) (ds:=[2,3,2,1151,2,7,2,3,2,71,2,5,2,3,2,11,2,41,2,3,2,5,2,43,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219371 : List Entry := [⟨2,4,2,10364349635639⟩,⟨3,6,5,10364349635611⟩,⟨11,2,6,10364349635587⟩,⟨27,13,9,10364349634279⟩,⟨2,23,4,10364349606977⟩,⟨3,11,3,10364349635551⟩,⟨11,9,8,10364349635177⟩,⟨27,18,10,10364349630059⟩]
private theorem at3219371 : Packed 3219371 :=
  packed_of_table table3219371 (by decide +kernel) ⟨p10364349635639,p10364349635611,p10364349635587,p10364349634279,p10364349606977,p10364349635551,p10364349635177,p10364349630059,True.intro⟩ (by decide +kernel)

theorem span3219371 {m : ℕ} (lo : 3219371 ≤ m) (hi : m < 3219389) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219371
  · simpa only [same] using at3219371
  · exact False.elim (no_prime_in_gap (start:=3219372) (ds:=[2,73,2,3,2,7,2,19,2,3,2,263,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219389 : List Entry := [⟨2,2,7,10364465533153⟩,⟨3,7,3,10364465533307⟩,⟨11,9,5,10364465533273⟩,⟨27,15,10,10364465529713⟩,⟨2,20,2,10364465526557⟩,⟨3,11,6,10364465533171⟩,⟨11,17,9,10364465530579⟩,⟨27,21,4,10364465522393⟩]
private theorem at3219389 : Packed 3219389 :=
  packed_of_table table3219389 (by decide +kernel) ⟨p10364465533153,p10364465533307,p10364465533273,p10364465529713,p10364465526557,p10364465533171,p10364465530579,p10364465522393,True.intro⟩ (by decide +kernel)

theorem span3219389 {m : ℕ} (lo : 3219389 ≤ m) (hi : m < 3219401) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219389
  · simpa only [same] using at3219389
  · exact False.elim (no_prime_in_gap (start:=3219390) (ds:=[2,7,2,3,2,5,2,61,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219401 : List Entry := [⟨2,8,10,10364542795757⟩,⟨3,6,4,10364542798787⟩,⟨11,12,2,10364542798667⟩,⟨27,17,3,10364542797227⟩,⟨2,10,11,10364542790827⟩,⟨3,25,9,10364542722623⟩,⟨11,3,8,10364542798369⟩,⟨27,19,6,10364542794583⟩]
private theorem at3219401 : Packed 3219401 :=
  packed_of_table table3219401 (by decide +kernel) ⟨p10364542795757,p10364542798787,p10364542798667,p10364542797227,p10364542790827,p10364542722623,p10364542798369,p10364542794583,True.intro⟩ (by decide +kernel)

theorem span3219401 {m : ℕ} (lo : 3219401 ≤ m) (hi : m < 3219421) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219401
  · simpa only [same] using at3219401
  · exact False.elim (no_prime_in_gap (start:=3219402) (ds:=[2,11,2,3,2,37,2,17,2,3,2,163,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3219421 : List Entry := [⟨2,5,8,10364671574797⟩,⟨3,17,3,10364671573643⟩,⟨11,9,10,10364671572193⟩,⟨27,10,9,10364671574057⟩,⟨2,20,2,10364671568477⟩,⟨3,21,13,10364671510009⟩,⟨11,11,12,10364671554427⟩,⟨27,15,11,10364671566737⟩]
private theorem at3219421 : Packed 3219421 :=
  packed_of_table table3219421 (by decide +kernel) ⟨p10364671574797,p10364671573643,p10364671572193,p10364671574057,p10364671568477,p10364671510009,p10364671554427,p10364671566737,True.intro⟩ (by decide +kernel)

theorem span3219421 {m : ℕ} (lo : 3219421 ≤ m) (hi : m < 3219431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219421
  · simpa only [same] using at3219421
  · exact False.elim (no_prime_in_gap (start:=3219422) (ds:=[2,3,2,5,2,1109,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219431 : List Entry := [⟨2,4,2,10364735963759⟩,⟨3,3,8,10364735963321⟩,⟨11,9,5,10364735963713⟩,⟨27,14,6,10364735963347⟩,⟨2,10,7,10364735963539⟩,⟨3,6,13,10364735909467⟩,⟨11,17,3,10364735962171⟩,⟨27,11,9,10364735962543⟩]
private theorem at3219431 : Packed 3219431 :=
  packed_of_table table3219431 (by decide +kernel) ⟨p10364735963759,p10364735963321,p10364735963713,p10364735963347,p10364735963539,p10364735909467,p10364735962171,p10364735962543,True.intro⟩ (by decide +kernel)

theorem span3219431 {m : ℕ} (lo : 3219431 ≤ m) (hi : m < 3219449) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219431
  · simpa only [same] using at3219431
  · exact False.elim (no_prime_in_gap (start:=3219432) (ds:=[2,7,2,3,2,13,2,257,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219449 : List Entry := [⟨2,5,4,10364851863589⟩,⟨3,6,5,10364851863571⟩,⟨11,2,6,10364851863547⟩,⟨27,11,9,10364851862383⟩,⟨2,16,10,10364851859591⟩,⟨3,19,3,10364851859419⟩,⟨11,9,13,10364851809289⟩,⟨27,18,2,10364851861043⟩]
private theorem at3219449 : Packed 3219449 :=
  packed_of_table table3219449 (by decide +kernel) ⟨p10364851863589,p10364851863571,p10364851863547,p10364851862383,p10364851859591,p10364851859419,p10364851809289,p10364851861043,True.intro⟩ (by decide +kernel)

theorem span3219449 {m : ℕ} (lo : 3219449 ≤ m) (hi : m < 3219457) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219449
  · simpa only [same] using at3219449
  · exact False.elim (no_prime_in_gap (start:=3219450) (ds:=[2,223,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
