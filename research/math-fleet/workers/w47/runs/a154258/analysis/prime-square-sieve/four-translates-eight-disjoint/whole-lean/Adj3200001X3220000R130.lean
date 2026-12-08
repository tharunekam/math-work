import AdjacentEightKernel
import Adj3200001X3220000P312
import Adj3200001X3220000P313

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218953 : List Entry := [⟨2,2,4,10361658416201⟩,⟨3,10,9,10361658415001⟩,⟨11,9,7,10361658416017⟩,⟨27,5,6,10361658416167⟩,⟨2,14,8,10361658415393⟩,⟨3,6,10,10361658413179⟩,⟨11,18,5,10361658413611⟩,⟨27,3,11,10361658408313⟩]
private theorem at3218953 : Packed 3218953 :=
  packed_of_table table3218953 (by decide +kernel) ⟨p10361658416201,p10361658415001,p10361658416017,p10361658416167,p10361658415393,p10361658413179,p10361658413611,p10361658408313,True.intro⟩ (by decide +kernel)

theorem span3218953 {m : ℕ} (lo : 3218953 ≤ m) (hi : m < 3218987) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218953
  · simpa only [same] using at3218953
  · exact False.elim (no_prime_in_gap (start:=3218954) (ds:=[2,3,2,7,2,673,2,3,2,11,2,5,2,3,2,13,2,7,2,3,2,5,2,1667,2,3,2,59,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218987 : List Entry := [⟨2,2,4,10361877306161⟩,⟨3,3,8,10361877305729⟩,⟨11,13,12,10361877285211⟩,⟨27,5,6,10361877306127⟩,⟨2,8,7,10361877305981⟩,⟨3,15,5,10361877305537⟩,⟨11,18,13,10361877249307⟩,⟨27,7,9,10361877305027⟩]
private theorem at3218987 : Packed 3218987 :=
  packed_of_table table3218987 (by decide +kernel) ⟨p10361877306161,p10361877305729,p10361877285211,p10361877306127,p10361877305981,p10361877305537,p10361877249307,p10361877305027,True.intro⟩ (by decide +kernel)

theorem span3218987 {m : ℕ} (lo : 3218987 ≤ m) (hi : m < 3218993) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218987
  · simpa only [same] using at3218987
  · exact False.elim (no_prime_in_gap (start:=3218988) (ds:=[2,83,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218993 : List Entry := [⟨2,10,4,10361915933987⟩,⟨3,9,2,10361915934017⟩,⟨11,16,3,10361915933069⟩,⟨27,13,6,10361915933779⟩,⟨2,14,8,10361915933233⟩,⟨3,3,11,10361915926129⟩,⟨11,2,9,10361915932903⟩,⟨27,6,10,10361915931043⟩]
private theorem at3218993 : Packed 3218993 :=
  packed_of_table table3218993 (by decide +kernel) ⟨p10361915933987,p10361915934017,p10361915933069,p10361915933779,p10361915933233,p10361915926129,p10361915932903,p10361915931043,True.intro⟩ (by decide +kernel)

theorem span3218993 {m : ℕ} (lo : 3218993 ≤ m) (hi : m < 3219019) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218993
  · simpa only [same] using at3218993
  · exact False.elim (no_prime_in_gap (start:=3218994) (ds:=[2,5,2,3,2,7,2,17,2,3,2,5,2,11,2,3,2,23,2,7,2,3,2,277,2]) (by decide +kernel) (by omega) hi prime)

private def table3219019 : List Entry := [⟨2,10,2,10362083322307⟩,⟨3,11,3,10362083322271⟩,⟨11,18,4,10362083319779⟩,⟨27,17,6,10362083320727⟩,⟨2,16,5,10362083321351⟩,⟨3,9,7,10362083322161⟩,⟨11,15,10,10362083318737⟩,⟨27,19,9,10362083317051⟩]
private theorem at3219019 : Packed 3219019 :=
  packed_of_table table3219019 (by decide +kernel) ⟨p10362083322307,p10362083322271,p10362083319779,p10362083320727,p10362083321351,p10362083322161,p10362083318737,p10362083317051,True.intro⟩ (by decide +kernel)

theorem span3219019 {m : ℕ} (lo : 3219019 ≤ m) (hi : m < 3219067) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219019
  · simpa only [same] using at3219019
  · exact False.elim (no_prime_in_gap (start:=3219020) (ds:=[2,3,2,43,2,5,2,3,2,11,2,61,2,3,2,5,2,19,2,3,2,7,2,1439,2,3,2,13,2,499,2,3,2,229,2,5,2,3,2,103,2,53,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219067 : List Entry := [⟨2,11,4,10362392350393⟩,⟨3,6,5,10362392350459⟩,⟨11,4,6,10362392350433⟩,⟨27,9,10,10362392347457⟩,⟨2,7,7,10362392350309⟩,⟨3,18,2,10362392347907⟩,⟨11,10,9,10362392349289⟩,⟨27,19,3,10362392346331⟩]
private theorem at3219067 : Packed 3219067 :=
  packed_of_table table3219067 (by decide +kernel) ⟨p10362392350393,p10362392350459,p10362392350433,p10362392347457,p10362392350309,p10362392347907,p10362392349289,p10362392346331,True.intro⟩ (by decide +kernel)

theorem span3219067 {m : ℕ} (lo : 3219067 ≤ m) (hi : m < 3219107) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219067
  · simpa only [same] using at3219067
  · exact False.elim (no_prime_in_gap (start:=3219068) (ds:=[2,3,2,31,2,11,2,3,2,47,2,1171,2,3,2,7,2,5,2,3,2,137,2,239,2,3,2,5,2,7,2,3,2,139,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219107 : List Entry := [⟨2,2,4,10362649877441⟩,⟨3,5,6,10362649877383⟩,⟨11,9,7,10362649877257⟩,⟨27,19,9,10362649872139⟩,⟨2,4,13,10362649823159⟩,⟨3,6,10,10362649874419⟩,⟨11,15,8,10362649876409⟩,⟨27,11,12,10362649856651⟩]
private theorem at3219107 : Packed 3219107 :=
  packed_of_table table3219107 (by decide +kernel) ⟨p10362649877441,p10362649877383,p10362649877257,p10362649872139,p10362649823159,p10362649874419,p10362649876409,p10362649856651,True.intro⟩ (by decide +kernel)

theorem span3219107 {m : ℕ} (lo : 3219107 ≤ m) (hi : m < 3219121) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219107
  · simpa only [same] using at3219107
  · exact False.elim (no_prime_in_gap (start:=3219108) (ds:=[2,43,2,3,2,19,2,5,2,3,2,347,2]) (by decide +kernel) (by omega) hi prime)

private def table3219121 : List Entry := [⟨2,10,4,10362740012579⟩,⟨3,3,5,10362740012617⟩,⟨11,8,6,10362740012567⟩,⟨27,9,11,10362740004713⟩,⟨2,2,10,10362740009617⟩,⟨3,17,9,10362740009891⟩,⟨11,6,8,10362740012203⟩,⟨27,11,12,10362739991843⟩]
private theorem at3219121 : Packed 3219121 :=
  packed_of_table table3219121 (by decide +kernel) ⟨p10362740012579,p10362740012617,p10362740012567,p10362740004713,p10362740009617,p10362740009891,p10362740012203,p10362739991843,True.intro⟩ (by decide +kernel)

theorem span3219121 {m : ℕ} (lo : 3219121 ≤ m) (hi : m < 3219127) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219121
  · simpa only [same] using at3219121
  · exact False.elim (no_prime_in_gap (start:=3219122) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219127 : List Entry := [⟨2,4,2,10362778642127⟩,⟨3,11,3,10362778642039⟩,⟨11,18,5,10362778639531⟩,⟨27,3,8,10362778641713⟩,⟨2,7,4,10362778642109⟩,⟨3,15,7,10362778641353⟩,⟨11,5,12,10362778621399⟩,⟨27,2,9,10362778640999⟩]
private theorem at3219127 : Packed 3219127 :=
  packed_of_table table3219127 (by decide +kernel) ⟨p10362778642127,p10362778642039,p10362778639531,p10362778641713,p10362778642109,p10362778641353,p10362778621399,p10362778640999,True.intro⟩ (by decide +kernel)

theorem span3219127 {m : ℕ} (lo : 3219127 ≤ m) (hi : m < 3219131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219127
  · simpa only [same] using at3219127
  · exact False.elim (no_prime_in_gap (start:=3219128) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219131 : List Entry := [⟨2,8,5,10362804395117⟩,⟨3,7,6,10362804395087⟩,⟨11,9,10,10362804392113⟩,⟨27,15,7,10362804394409⟩,⟨2,20,11,10362804380477⟩,⟨3,12,4,10362804395011⟩,⟨11,11,12,10362804374347⟩,⟨27,5,9,10362804394027⟩]
private theorem at3219131 : Packed 3219131 :=
  packed_of_table table3219131 (by decide +kernel) ⟨p10362804395117,p10362804395087,p10362804392113,p10362804394409,p10362804380477,p10362804395011,p10362804374347,p10362804394027,True.intro⟩ (by decide +kernel)

theorem span3219131 {m : ℕ} (lo : 3219131 ≤ m) (hi : m < 3219157) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219131
  · simpa only [same] using at3219131
  · exact False.elim (no_prime_in_gap (start:=3219132) (ds:=[2,31,2,3,2,17,2,7,2,3,2,967,2,5,2,3,2,23,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219157 : List Entry := [⟨2,7,4,10362971790629⟩,⟨3,5,6,10362971790583⟩,⟨11,9,5,10362971790601⟩,⟨27,17,9,10362971787923⟩,⟨2,2,8,10362971790209⟩,⟨3,3,7,10362971790481⟩,⟨11,16,3,10362971789669⟩,⟨27,11,12,10362971769851⟩]
private theorem at3219157 : Packed 3219157 :=
  packed_of_table table3219157 (by decide +kernel) ⟨p10362971790629,p10362971790583,p10362971790601,p10362971787923,p10362971790209,p10362971790481,p10362971789669,p10362971769851,True.intro⟩ (by decide +kernel)

theorem span3219157 {m : ℕ} (lo : 3219157 ≤ m) (hi : m < 3219179) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219157
  · simpa only [same] using at3219157
  · exact False.elim (no_prime_in_gap (start:=3219158) (ds:=[2,3,2,11,2,461,2,3,2,7,2,151,2,3,2,101,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
