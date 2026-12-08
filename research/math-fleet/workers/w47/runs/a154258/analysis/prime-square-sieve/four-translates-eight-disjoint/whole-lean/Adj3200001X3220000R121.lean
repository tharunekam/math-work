import AdjacentEightKernel
import Adj3200001X3220000P305

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217693 : List Entry := [⟨2,11,4,10353548242153⟩,⟨3,15,10,10353548238617⟩,⟨11,6,8,10353548241811⟩,⟨27,9,5,10353548242217⟩,⟨2,4,13,10353548187959⟩,⟨3,23,9,10353548212439⟩,⟨11,16,6,10353548241209⟩,⟨27,21,2,10353548231329⟩]
private theorem at3217693 : Packed 3217693 :=
  packed_of_table table3217693 (by decide +kernel) ⟨p10353548242153,p10353548238617,p10353548241811,p10353548242217,p10353548187959,p10353548212439,p10353548241209,p10353548231329,True.intro⟩ (by decide +kernel)

theorem span3217693 {m : ℕ} (lo : 3217693 ≤ m) (hi : m < 3217699) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217693
  · simpa only [same] using at3217693
  · exact False.elim (no_prime_in_gap (start:=3217694) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3217699 : List Entry := [⟨2,2,4,10353586854593⟩,⟨3,14,3,10353586854223⟩,⟨11,10,6,10353586854493⟩,⟨27,15,5,10353586853993⟩,⟨2,7,7,10353586854421⟩,⟨3,17,9,10353586851851⟩,⟨11,9,8,10353586854137⟩,⟨27,6,11,10353586846699⟩]
private theorem at3217699 : Packed 3217699 :=
  packed_of_table table3217699 (by decide +kernel) ⟨p10353586854593,p10353586854223,p10353586854493,p10353586853993,p10353586854421,p10353586851851,p10353586854137,p10353586846699,True.intro⟩ (by decide +kernel)

theorem span3217699 {m : ℕ} (lo : 3217699 ≤ m) (hi : m < 3217727) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217699
  · simpa only [same] using at3217699
  · exact False.elim (no_prime_in_gap (start:=3217700) (ds:=[2,3,2,421,2,5,2,3,2,11,2,7,2,3,2,5,2,359,2,3,2,13,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217727 : List Entry := [⟨2,4,2,10353767046527⟩,⟨3,6,5,10353767046499⟩,⟨11,16,3,10353767045549⟩,⟨27,2,9,10353767045399⟩,⟨2,20,7,10353767039597⟩,⟨3,3,11,10353767038609⟩,⟨11,18,4,10353767043947⟩,⟨27,24,8,10353766999747⟩]
private theorem at3217727 : Packed 3217727 :=
  packed_of_table table3217727 (by decide +kernel) ⟨p10353767046527,p10353767046499,p10353767045549,p10353767045399,p10353767039597,p10353767038609,p10353767043947,p10353766999747,True.intro⟩ (by decide +kernel)

theorem span3217727 {m : ℕ} (lo : 3217727 ≤ m) (hi : m < 3217741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217727
  · simpa only [same] using at3217727
  · exact False.elim (no_prime_in_gap (start:=3217728) (ds:=[2,1489,2,3,2,43,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3217741 : List Entry := [⟨2,2,4,10353857143073⟩,⟨3,11,3,10353857142991⟩,⟨11,24,11,10353857088803⟩,⟨27,17,6,10353857141447⟩,⟨2,4,7,10353857142911⟩,⟨3,9,13,10353857088761⟩,⟨11,27,8,10353856946233⟩,⟨27,19,12,10353857118191⟩]
private theorem at3217741 : Packed 3217741 :=
  packed_of_table table3217741 (by decide +kernel) ⟨p10353857143073,p10353857142991,p10353857088803,p10353857141447,p10353857142911,p10353857088761,p10353856946233,p10353857118191,True.intro⟩ (by decide +kernel)

theorem span3217741 {m : ℕ} (lo : 3217741 ≤ m) (hi : m < 3217757) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217741
  · simpa only [same] using at3217741
  · exact False.elim (no_prime_in_gap (start:=3217742) (ds:=[2,3,2,5,2,13,2,3,2,1031,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217757 : List Entry := [⟨2,2,4,10353960111041⟩,⟨3,9,2,10353960111017⟩,⟨11,4,6,10353960110993⟩,⟨27,3,8,10353960110633⟩,⟨2,17,10,10353960106429⟩,⟨3,21,7,10353960099937⟩,⟨11,10,9,10353960109849⟩,⟨27,6,11,10353960103147⟩]
private theorem at3217757 : Packed 3217757 :=
  packed_of_table table3217757 (by decide +kernel) ⟨p10353960111041,p10353960111017,p10353960110993,p10353960110633,p10353960106429,p10353960099937,p10353960109849,p10353960103147,True.intro⟩ (by decide +kernel)

theorem span3217757 {m : ℕ} (lo : 3217757 ≤ m) (hi : m < 3217763) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217757
  · simpa only [same] using at3217757
  · exact False.elim (no_prime_in_gap (start:=3217758) (ds:=[2,101,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217763 : List Entry := [⟨2,17,5,10353998722549⟩,⟨3,11,3,10353998724079⟩,⟨11,7,6,10353998724103⟩,⟨27,9,7,10353998723993⟩,⟨2,10,10,10353998721091⟩,⟨3,12,4,10353998724019⟩,⟨11,3,8,10353998723737⟩,⟨27,19,9,10353998718859⟩]
private theorem at3217763 : Packed 3217763 :=
  packed_of_table table3217763 (by decide +kernel) ⟨p10353998722549,p10353998724079,p10353998724103,p10353998723993,p10353998721091,p10353998724019,p10353998723737,p10353998718859,True.intro⟩ (by decide +kernel)

theorem span3217763 {m : ℕ} (lo : 3217763 ≤ m) (hi : m < 3217771) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217763
  · simpa only [same] using at3217763
  · exact False.elim (no_prime_in_gap (start:=3217764) (ds:=[2,5,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3217771 : List Entry := [⟨2,7,4,10354050208421⟩,⟨3,9,2,10354050208409⟩,⟨11,3,8,10354050208009⟩,⟨27,13,3,10354050208231⟩,⟨2,10,5,10354050208363⟩,⟨3,6,7,10354050208267⟩,⟨11,17,6,10354050206791⟩,⟨27,18,11,10354050197963⟩]
private theorem at3217771 : Packed 3217771 :=
  packed_of_table table3217771 (by decide +kernel) ⟨p10354050208421,p10354050208409,p10354050208009,p10354050208231,p10354050208363,p10354050208267,p10354050206791,p10354050197963,True.intro⟩ (by decide +kernel)

theorem span3217771 {m : ℕ} (lo : 3217771 ≤ m) (hi : m < 3217787) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217771
  · simpa only [same] using at3217771
  · exact False.elim (no_prime_in_gap (start:=3217772) (ds:=[2,3,2,5,2,17,2,3,2,7,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217787 : List Entry := [⟨2,7,10,10354153174333⟩,⟨3,17,9,10354153174619⟩,⟨11,6,4,10354153177363⟩,⟨27,2,6,10354153177331⟩,⟨2,22,16,10354152185491⟩,⟨3,11,12,10354153156547⟩,⟨11,20,3,10354153170611⟩,⟨27,21,2,10354153166449⟩]
private theorem at3217787 : Packed 3217787 :=
  packed_of_table table3217787 (by decide +kernel) ⟨p10354153174333,p10354153174619,p10354153177363,p10354153177331,p10354152185491,p10354153156547,p10354153170611,p10354153166449,True.intro⟩ (by decide +kernel)

theorem span3217787 {m : ℕ} (lo : 3217787 ≤ m) (hi : m < 3217793) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217787
  · simpa only [same] using at3217787
  · exact False.elim (no_prime_in_gap (start:=3217788) (ds:=[2,53,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217793 : List Entry := [⟨2,4,2,10354191790847⟩,⟨3,9,5,10354191790793⟩,⟨11,7,6,10354191790783⟩,⟨27,11,9,10354191789631⟩,⟨2,2,7,10354191790681⟩,⟨3,6,11,10354191782923⟩,⟨11,21,8,10354191779473⟩,⟨27,19,12,10354191765959⟩]
private theorem at3217793 : Packed 3217793 :=
  packed_of_table table3217793 (by decide +kernel) ⟨p10354191790847,p10354191790793,p10354191790783,p10354191789631,p10354191790681,p10354191782923,p10354191779473,p10354191765959,True.intro⟩ (by decide +kernel)

theorem span3217793 {m : ℕ} (lo : 3217793 ≤ m) (hi : m < 3217807) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217793
  · simpa only [same] using at3217793
  · exact False.elim (no_prime_in_gap (start:=3217794) (ds:=[2,5,2,3,2,13,2,59,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3217807 : List Entry := [⟨2,4,2,10354281889247⟩,⟨3,6,8,10354281888803⟩,⟨11,15,7,10354281888481⟩,⟨27,10,6,10354281889157⟩,⟨2,7,4,10354281889229⟩,⟨3,5,9,10354281888091⟩,⟨11,17,3,10354281887659⟩,⟨27,18,5,10354281886667⟩]
private theorem at3217807 : Packed 3217807 :=
  packed_of_table table3217807 (by decide +kernel) ⟨p10354281889247,p10354281888803,p10354281888481,p10354281889157,p10354281889229,p10354281888091,p10354281887659,p10354281886667,True.intro⟩ (by decide +kernel)

theorem span3217807 {m : ℕ} (lo : 3217807 ≤ m) (hi : m < 3217813) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217807
  · simpa only [same] using at3217807
  · exact False.elim (no_prime_in_gap (start:=3217808) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
