import AdjacentEightKernel
import Adj3200001X3220000P272
import Adj3200001X3220000P273

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211841 : List Entry := [⟨2,5,4,10315922609269⟩,⟨3,3,5,10315922609257⟩,⟨11,10,3,10315922609233⟩,⟨27,15,2,10315922608697⟩,⟨2,2,8,10315922608841⟩,⟨3,9,7,10315922609081⟩,⟨11,16,9,10315922607149⟩,⟨27,17,6,10315922607647⟩]
private theorem at3211841 : Packed 3211841 :=
  packed_of_table table3211841 (by decide +kernel) ⟨p10315922609269,p10315922609257,p10315922609233,p10315922608697,p10315922608841,p10315922609081,p10315922607149,p10315922607647,True.intro⟩ (by decide +kernel)

theorem span3211841 {m : ℕ} (lo : 3211841 ≤ m) (hi : m < 3211843) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211841
  · simpa only [same] using at3211841
  · exact False.elim (no_prime_in_gap (start:=3211842) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211843 : List Entry := [⟨2,4,2,10315935456647⟩,⟨3,5,3,10315935456643⟩,⟨11,9,7,10315935456457⟩,⟨27,15,10,10315935453041⟩,⟨2,2,4,10315935456641⟩,⟨3,13,9,10315935455263⟩,⟨11,23,6,10315935427939⟩,⟨27,8,12,10315935435919⟩]
private theorem at3211843 : Packed 3211843 :=
  packed_of_table table3211843 (by decide +kernel) ⟨p10315935456647,p10315935456643,p10315935456457,p10315935453041,p10315935456641,p10315935455263,p10315935427939,p10315935435919,True.intro⟩ (by decide +kernel)

theorem span3211843 {m : ℕ} (lo : 3211843 ≤ m) (hi : m < 3211867) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211843
  · simpa only [same] using at3211843
  · exact False.elim (no_prime_in_gap (start:=3211844) (ds:=[2,3,2,349,2,103,2,3,2,53,2,5,2,3,2,7,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211867 : List Entry := [⟨2,10,4,10316089625627⟩,⟨3,9,7,10316089625489⟩,⟨11,15,8,10316089624649⟩,⟨27,13,6,10316089625419⟩,⟨2,16,5,10316089624679⟩,⟨3,19,3,10316089621507⟩,⟨11,2,9,10316089624543⟩,⟨27,18,10,10316089620107⟩]
private theorem at3211867 : Packed 3211867 :=
  packed_of_table table3211867 (by decide +kernel) ⟨p10316089625627,p10316089625489,p10316089624649,p10316089625419,p10316089624679,p10316089621507,p10316089624543,p10316089620107,True.intro⟩ (by decide +kernel)

theorem span3211867 {m : ℕ} (lo : 3211867 ≤ m) (hi : m < 3211883) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211867
  · simpa only [same] using at3211867
  · exact False.elim (no_prime_in_gap (start:=3211868) (ds:=[2,3,2,13,2,7,2,3,2,409,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211883 : List Entry := [⟨2,4,5,10316192405663⟩,⟨3,3,7,10316192405521⟩,⟨11,15,2,10316192405089⟩,⟨27,17,9,10316192402963⟩,⟨2,2,8,10316192405249⟩,⟨3,19,3,10316192401507⟩,⟨11,10,12,10316192384909⟩,⟨27,21,11,10316192386849⟩]
private theorem at3211883 : Packed 3211883 :=
  packed_of_table table3211883 (by decide +kernel) ⟨p10316192405663,p10316192405521,p10316192405089,p10316192402963,p10316192405249,p10316192401507,p10316192384909,p10316192386849,True.intro⟩ (by decide +kernel)

theorem span3211883 {m : ℕ} (lo : 3211883 ≤ m) (hi : m < 3211889) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211883
  · simpa only [same] using at3211883
  · exact False.elim (no_prime_in_gap (start:=3211884) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211889 : List Entry := [⟨2,10,10,10316230945243⟩,⟨3,15,2,10316230947713⟩,⟨11,12,7,10316230948019⟩,⟨27,11,9,10316230947103⟩,⟨2,4,11,10316230940399⟩,⟨3,8,12,10316230927567⟩,⟨11,9,8,10316230947857⟩,⟨27,18,5,10316230945739⟩]
private theorem at3211889 : Packed 3211889 :=
  packed_of_table table3211889 (by decide +kernel) ⟨p10316230945243,p10316230947713,p10316230948019,p10316230947103,p10316230940399,p10316230927567,p10316230947857,p10316230945739,True.intro⟩ (by decide +kernel)

theorem span3211889 {m : ℕ} (lo : 3211889 ≤ m) (hi : m < 3211891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211889
  · simpa only [same] using at3211889
  · exact False.elim (no_prime_in_gap (start:=3211890) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211891 : List Entry := [⟨2,4,11,10316243787959⟩,⟨3,6,4,10316243795867⟩,⟨11,12,5,10316243795723⟩,⟨27,10,6,10316243795789⟩,⟨2,22,8,10316243777731⟩,⟨3,9,7,10316243795681⟩,⟨11,5,12,10316243775151⟩,⟨27,19,9,10316243790571⟩]
private theorem at3211891 : Packed 3211891 :=
  packed_of_table table3211891 (by decide +kernel) ⟨p10316243787959,p10316243795867,p10316243795723,p10316243795789,p10316243777731,p10316243795681,p10316243775151,p10316243790571,True.intro⟩ (by decide +kernel)

theorem span3211891 {m : ℕ} (lo : 3211891 ≤ m) (hi : m < 3211909) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211891
  · simpa only [same] using at3211891
  · exact False.elim (no_prime_in_gap (start:=3211892) (ds:=[2,3,2,5,2,13,2,3,2,7,2,79,2,3,2,1583,2]) (by decide +kernel) (by omega) hi prime)

private def table3211909 : List Entry := [⟨2,10,2,10316359424227⟩,⟨3,7,6,10316359424207⟩,⟨11,9,8,10316359423817⟩,⟨27,15,7,10316359423529⟩,⟨2,2,10,10316359421257⟩,⟨3,21,4,10316359413329⟩,⟨11,24,11,10316359370003⟩,⟨27,19,3,10316359420123⟩]
private theorem at3211909 : Packed 3211909 :=
  packed_of_table table3211909 (by decide +kernel) ⟨p10316359424227,p10316359424207,p10316359423817,p10316359423529,p10316359421257,p10316359413329,p10316359370003,p10316359420123,True.intro⟩ (by decide +kernel)

theorem span3211909 {m : ℕ} (lo : 3211909 ≤ m) (hi : m < 3211919) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211909
  · simpa only [same] using at3211909
  · exact False.elim (no_prime_in_gap (start:=3211910) (ds:=[2,3,2,67,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211919 : List Entry := [⟨2,7,4,10316423662541⟩,⟨3,3,5,10316423662537⟩,⟨11,18,2,10316423659987⟩,⟨27,10,6,10316423662469⟩,⟨2,5,8,10316423662117⟩,⟨3,11,3,10316423662471⟩,⟨11,17,9,10316423659819⟩,⟨27,6,7,10316423662411⟩]
private theorem at3211919 : Packed 3211919 :=
  packed_of_table table3211919 (by decide +kernel) ⟨p10316423662541,p10316423662537,p10316423659987,p10316423662469,p10316423662117,p10316423662471,p10316423659819,p10316423662411,True.intro⟩ (by decide +kernel)

theorem span3211919 {m : ℕ} (lo : 3211919 ≤ m) (hi : m < 3211937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211919
  · simpa only [same] using at3211919
  · exact False.elim (no_prime_in_gap (start:=3211920) (ds:=[2,89,2,3,2,5,2,23,2,3,2,19,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211937 : List Entry := [⟨2,5,4,10316539291957⟩,⟨3,9,5,10316539291913⟩,⟨11,3,8,10316539291537⟩,⟨27,13,6,10316539291699⟩,⟨2,7,7,10316539291789⟩,⟨3,14,9,10316539290439⟩,⟨11,16,3,10316539290989⟩,⟨27,21,11,10316539273129⟩]
private theorem at3211937 : Packed 3211937 :=
  packed_of_table table3211937 (by decide +kernel) ⟨p10316539291957,p10316539291913,p10316539291537,p10316539291699,p10316539291789,p10316539290439,p10316539290989,p10316539273129,True.intro⟩ (by decide +kernel)

theorem span3211937 {m : ℕ} (lo : 3211937 ≤ m) (hi : m < 3211939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211937
  · simpa only [same] using at3211937
  · exact False.elim (no_prime_in_gap (start:=3211938) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211939 : List Entry := [⟨2,7,4,10316552139701⟩,⟨3,11,3,10316552139631⟩,⟨11,20,6,10316552132903⟩,⟨27,6,7,10316552139571⟩,⟨2,4,11,10316552131799⟩,⟨3,19,12,10316552114807⟩,⟨11,12,13,10316552085299⟩,⟨27,15,2,10316552139137⟩]
private theorem at3211939 : Packed 3211939 :=
  packed_of_table table3211939 (by decide +kernel) ⟨p10316552139701,p10316552139631,p10316552132903,p10316552139571,p10316552131799,p10316552114807,p10316552085299,p10316552139137,True.intro⟩ (by decide +kernel)

theorem span3211939 {m : ℕ} (lo : 3211939 ≤ m) (hi : m < 3211979) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211939
  · simpa only [same] using at3211939
  · exact False.elim (no_prime_in_gap (start:=3211940) (ds:=[2,3,2,7,2,5,2,3,2,13,2,757,2,3,2,5,2,7,2,3,2,97,2,17,2,3,2,11,2,19,2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
