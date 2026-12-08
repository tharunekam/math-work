import AdjacentEightKernel
import Adj3200001X3220000P283
import Adj3200001X3220000P284

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214027 : List Entry := [⟨2,5,4,10329969556717⟩,⟨3,11,3,10329969556639⟩,⟨11,9,7,10329969556537⟩,⟨27,18,14,10329969412043⟩,⟨2,17,5,10329969555109⟩,⟨3,13,9,10329969555343⟩,⟨11,21,8,10329969545353⟩,⟨27,27,10,10329969357313⟩]
private theorem at3214027 : Packed 3214027 :=
  packed_of_table table3214027 (by decide +kernel) ⟨p10329969556717,p10329969556639,p10329969556537,p10329969412043,p10329969555109,p10329969555343,p10329969545353,p10329969357313,True.intro⟩ (by decide +kernel)

theorem span3214027 {m : ℕ} (lo : 3214027 ≤ m) (hi : m < 3214039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214027
  · simpa only [same] using at3214027
  · exact False.elim (no_prime_in_gap (start:=3214028) (ds:=[2,3,2,41,2,829,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3214039 : List Entry := [⟨2,7,7,10330046693341⟩,⟨3,6,4,10330046693507⟩,⟨11,9,2,10330046693497⟩,⟨27,13,9,10330046692159⟩,⟨2,11,8,10330046692993⟩,⟨3,17,6,10330046691863⟩,⟨11,12,5,10330046693363⟩,⟨27,19,3,10330046689363⟩]
private theorem at3214039 : Packed 3214039 :=
  packed_of_table table3214039 (by decide +kernel) ⟨p10330046693341,p10330046693507,p10330046693497,p10330046692159,p10330046692993,p10330046691863,p10330046693363,p10330046689363,True.intro⟩ (by decide +kernel)

theorem span3214039 {m : ℕ} (lo : 3214039 ≤ m) (hi : m < 3214051) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214039
  · simpa only [same] using at3214039
  · exact False.elim (no_prime_in_gap (start:=3214040) (ds:=[2,3,2,7,2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3214051 : List Entry := [⟨2,7,4,10330123830581⟩,⟨3,3,5,10330123830577⟩,⟨11,9,8,10330123830137⟩,⟨27,13,3,10330123830391⟩,⟨2,10,7,10330123830379⟩,⟨3,2,6,10330123830539⟩,⟨11,12,13,10330123776179⟩,⟨27,15,2,10330123830017⟩]
private theorem at3214051 : Packed 3214051 :=
  packed_of_table table3214051 (by decide +kernel) ⟨p10330123830581,p10330123830577,p10330123830137,p10330123830391,p10330123830379,p10330123830539,p10330123776179,p10330123830017,True.intro⟩ (by decide +kernel)

theorem span3214051 {m : ℕ} (lo : 3214051 ≤ m) (hi : m < 3214061) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214051
  · simpa only [same] using at3214051
  · exact False.elim (no_prime_in_gap (start:=3214052) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214061 : List Entry := [⟨2,10,2,10330188111667⟩,⟨3,9,7,10330188111521⟩,⟨11,12,5,10330188111563⟩,⟨27,7,6,10330188111671⟩,⟨2,13,8,10330188111049⟩,⟨3,14,3,10330188111343⟩,⟨11,4,9,10330188110573⟩,⟨27,6,11,10330188103819⟩]
private theorem at3214061 : Packed 3214061 :=
  packed_of_table table3214061 (by decide +kernel) ⟨p10330188111667,p10330188111521,p10330188111563,p10330188111671,p10330188111049,p10330188111343,p10330188110573,p10330188103819,True.intro⟩ (by decide +kernel)

theorem span3214061 {m : ℕ} (lo : 3214061 ≤ m) (hi : m < 3214073) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214061
  · simpa only [same] using at3214061
  · exact False.elim (no_prime_in_gap (start:=3214062) (ds:=[2,317,2,3,2,727,2,1543,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214073 : List Entry := [⟨2,2,4,10330265249321⟩,⟨3,15,10,10330265245697⟩,⟨11,9,5,10330265249281⟩,⟨27,11,6,10330265249203⟩,⟨2,20,13,10330265188277⟩,⟨3,18,11,10330265238827⟩,⟨11,16,3,10330265248349⟩,⟨27,8,12,10330265228599⟩]
private theorem at3214073 : Packed 3214073 :=
  packed_of_table table3214073 (by decide +kernel) ⟨p10330265249321,p10330265245697,p10330265249281,p10330265249203,p10330265188277,p10330265238827,p10330265248349,p10330265228599,True.intro⟩ (by decide +kernel)

theorem span3214073 {m : ℕ} (lo : 3214073 ≤ m) (hi : m < 3214087) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214073
  · simpa only [same] using at3214073
  · exact False.elim (no_prime_in_gap (start:=3214074) (ds:=[2,5,2,3,2,11,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214087 : List Entry := [⟨2,2,4,10330355243561⟩,⟨3,5,3,10330355243563⟩,⟨11,4,6,10330355243513⟩,⟨27,15,7,10330355242817⟩,⟨2,7,2,10330355243557⟩,⟨3,6,11,10330355235643⟩,⟨11,24,5,10330355197187⟩,⟨27,27,10,10330355044153⟩]
private theorem at3214087 : Packed 3214087 :=
  packed_of_table table3214087 (by decide +kernel) ⟨p10330355243561,p10330355243563,p10330355243513,p10330355242817,p10330355243557,p10330355235643,p10330355197187,p10330355044153,True.intro⟩ (by decide +kernel)

theorem span3214087 {m : ℕ} (lo : 3214087 ≤ m) (hi : m < 3214091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214087
  · simpa only [same] using at3214087
  · exact False.elim (no_prime_in_gap (start:=3214088) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214091 : List Entry := [⟨2,7,4,10330380956261⟩,⟨3,6,5,10330380956251⟩,⟨11,17,6,10330380954631⟩,⟨27,10,3,10330380956249⟩,⟨2,20,2,10330380949517⟩,⟨3,21,7,10330380945169⟩,⟨11,9,11,10330380948337⟩,⟨27,12,8,10330380955723⟩]
private theorem at3214091 : Packed 3214091 :=
  packed_of_table table3214091 (by decide +kernel) ⟨p10330380956261,p10330380956251,p10330380954631,p10330380956249,p10330380949517,p10330380945169,p10330380948337,p10330380955723,True.intro⟩ (by decide +kernel)

theorem span3214091 {m : ℕ} (lo : 3214091 ≤ m) (hi : m < 3214103) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214091
  · simpa only [same] using at3214091
  · exact False.elim (no_prime_in_gap (start:=3214092) (ds:=[2,227,2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214103 : List Entry := [⟨2,16,10,10330458090599⟩,⟨3,3,7,10330458094441⟩,⟨11,17,6,10330458092959⟩,⟨27,13,3,10330458094399⟩,⟨2,23,11,10330458058033⟩,⟨3,24,8,10330458047803⟩,⟨11,15,13,10330458039721⟩,⟨27,7,9,10330458093467⟩]
private theorem at3214103 : Packed 3214103 :=
  packed_of_table table3214103 (by decide +kernel) ⟨p10330458090599,p10330458094441,p10330458092959,p10330458094399,p10330458058033,p10330458047803,p10330458039721,p10330458093467,True.intro⟩ (by decide +kernel)

theorem span3214103 {m : ℕ} (lo : 3214103 ≤ m) (hi : m < 3214109) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214103
  · simpa only [same] using at3214103
  · exact False.elim (no_prime_in_gap (start:=3214104) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214109 : List Entry := [⟨2,2,7,10330496663713⟩,⟨3,11,3,10330496663791⟩,⟨11,16,6,10330496662841⟩,⟨27,15,10,10330496660273⟩,⟨2,10,8,10330496663387⟩,⟨3,21,5,10330496652913⟩,⟨11,17,9,10330496661139⟩,⟨27,6,11,10330496655979⟩]
private theorem at3214109 : Packed 3214109 :=
  packed_of_table table3214109 (by decide +kernel) ⟨p10330496663713,p10330496663791,p10330496662841,p10330496660273,p10330496663387,p10330496652913,p10330496661139,p10330496655979,True.intro⟩ (by decide +kernel)

theorem span3214109 {m : ℕ} (lo : 3214109 ≤ m) (hi : m < 3214129) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214109
  · simpa only [same] using at3214109
  · exact False.elim (no_prime_in_gap (start:=3214110) (ds:=[2,31,2,3,2,5,2,73,2,3,2,43,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3214129 : List Entry := [⟨2,11,8,10330625228113⟩,⟨3,13,6,10330625228347⟩,⟨11,10,9,10330625227441⟩,⟨27,19,3,10330625224483⟩,⟨2,22,4,10330625210923⟩,⟨3,21,5,10330625217673⟩,⟨11,12,10,10330625225483⟩,⟨27,15,11,10330625220137⟩]
private theorem at3214129 : Packed 3214129 :=
  packed_of_table table3214129 (by decide +kernel) ⟨p10330625228113,p10330625228347,p10330625227441,p10330625224483,p10330625210923,p10330625217673,p10330625225483,p10330625220137,True.intro⟩ (by decide +kernel)

theorem span3214129 {m : ℕ} (lo : 3214129 ≤ m) (hi : m < 3214147) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214129
  · simpa only [same] using at3214129
  · exact False.elim (no_prime_in_gap (start:=3214130) (ds:=[2,3,2,13,2,5,2,3,2,17,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
