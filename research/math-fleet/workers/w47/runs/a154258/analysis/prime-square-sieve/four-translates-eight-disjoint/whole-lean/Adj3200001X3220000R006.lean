import AdjacentEightKernel
import Adj3200001X3220000P209
import Adj3200001X3220000P210

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3200773 : List Entry := [⟨2,5,4,10244947797517⟩,⟨3,13,9,10244947796143⟩,⟨11,17,3,10244947795939⟩,⟨27,9,7,10244947797353⟩,⟨2,11,8,10244947797001⟩,⟨3,18,2,10244947794947⟩,⟨11,12,10,10244947794371⟩,⟨27,3,11,10244947789633⟩]
private theorem at3200773 : Packed 3200773 :=
  packed_of_table table3200773 (by decide +kernel) ⟨p10244947797517,p10244947796143,p10244947795939,p10244947797353,p10244947797001,p10244947794947,p10244947794371,p10244947789633,True.intro⟩ (by decide +kernel)

theorem span3200773 {m : ℕ} (lo : 3200773 ≤ m) (hi : m < 3200779) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200773
  · simpa only [same] using at3200773
  · exact False.elim (no_prime_in_gap (start:=3200774) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3200779 : List Entry := [⟨2,4,2,10244986206839⟩,⟨3,11,9,10244986205599⟩,⟨11,2,6,10244986206787⟩,⟨27,14,3,10244986206487⟩,⟨2,17,5,10244986205221⟩,⟨3,8,12,10244986186087⟩,⟨11,15,7,10244986206073⟩,⟨27,12,8,10244986206283⟩]
private theorem at3200779 : Packed 3200779 :=
  packed_of_table table3200779 (by decide +kernel) ⟨p10244986206839,p10244986205599,p10244986206787,p10244986206487,p10244986205221,p10244986186087,p10244986206073,p10244986206283,True.intro⟩ (by decide +kernel)

theorem span3200779 {m : ℕ} (lo : 3200779 ≤ m) (hi : m < 3200789) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200779
  · simpa only [same] using at3200779
  · exact False.elim (no_prime_in_gap (start:=3200780) (ds:=[2,3,2,1321,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200789 : List Entry := [⟨2,10,2,10245050222467⟩,⟨3,14,9,10245050220991⟩,⟨11,7,12,10245050201783⟩,⟨27,13,3,10245050222311⟩,⟨2,17,4,10245050220917⟩,⟨3,19,6,10245050218279⟩,⟨11,24,10,10245050173139⟩,⟨27,6,14,10245050080411⟩]
private theorem at3200789 : Packed 3200789 :=
  packed_of_table table3200789 (by decide +kernel) ⟨p10245050222467,p10245050220991,p10245050201783,p10245050222311,p10245050220917,p10245050218279,p10245050173139,p10245050080411,True.intro⟩ (by decide +kernel)

theorem span3200789 {m : ℕ} (lo : 3200789 ≤ m) (hi : m < 3200801) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200789
  · simpa only [same] using at3200789
  · exact False.elim (no_prime_in_gap (start:=3200790) (ds:=[2,11,2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200801 : List Entry := [⟨2,7,7,10245127041421⟩,⟨3,12,4,10245127041451⟩,⟨11,9,5,10245127041553⟩,⟨27,14,6,10245127041187⟩,⟨2,10,13,10245126987259⟩,⟨3,21,2,10245127030657⟩,⟨11,17,9,10245127038859⟩,⟨27,6,8,10245127041179⟩]
private theorem at3200801 : Packed 3200801 :=
  packed_of_table table3200801 (by decide +kernel) ⟨p10245127041421,p10245127041451,p10245127041553,p10245127041187,p10245126987259,p10245127030657,p10245127038859,p10245127041179,True.intro⟩ (by decide +kernel)

theorem span3200801 {m : ℕ} (lo : 3200801 ≤ m) (hi : m < 3200807) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200801
  · simpa only [same] using at3200801
  · exact False.elim (no_prime_in_gap (start:=3200802) (ds:=[2,907,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200807 : List Entry := [⟨2,4,2,10245165451247⟩,⟨3,11,3,10245165451159⟩,⟨11,10,9,10245165450049⟩,⟨27,15,10,10245165447641⟩,⟨2,7,4,10245165451229⟩,⟨3,6,8,10245165450803⟩,⟨11,14,12,10245165430147⟩,⟨27,22,6,10245165433501⟩]
private theorem at3200807 : Packed 3200807 :=
  packed_of_table table3200807 (by decide +kernel) ⟨p10245165451247,p10245165451159,p10245165450049,p10245165447641,p10245165451229,p10245165450803,p10245165430147,p10245165433501,True.intro⟩ (by decide +kernel)

theorem span3200807 {m : ℕ} (lo : 3200807 ≤ m) (hi : m < 3200837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200807
  · simpa only [same] using at3200807
  · exact False.elim (no_prime_in_gap (start:=3200808) (ds:=[2,59,2,3,2,7,2,5,2,3,2,1193,2,13,2,3,2,5,2,7,2,3,2,73,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200837 : List Entry := [⟨2,2,8,10245357500129⟩,⟨3,5,3,10245357500563⟩,⟨11,4,6,10245357500513⟩,⟨27,18,2,10245357498011⟩,⟨2,17,5,10245357498949⟩,⟨3,12,4,10245357500419⟩,⟨11,9,7,10245357500377⟩,⟨27,21,11,10245357481729⟩]
private theorem at3200837 : Packed 3200837 :=
  packed_of_table table3200837 (by decide +kernel) ⟨p10245357500129,p10245357500563,p10245357500513,p10245357498011,p10245357498949,p10245357500419,p10245357500377,p10245357481729,True.intro⟩ (by decide +kernel)

theorem span3200837 {m : ℕ} (lo : 3200837 ≤ m) (hi : m < 3200839) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200837
  · simpa only [same] using at3200837
  · exact False.elim (no_prime_in_gap (start:=3200838) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3200839 : List Entry := [⟨2,2,5,10245370303897⟩,⟨3,11,9,10245370302679⟩,⟨11,10,3,10245370303873⟩,⟨27,5,6,10245370303879⟩,⟨2,26,2,10245370182529⟩,⟨3,18,11,10245370293419⟩,⟨11,3,8,10245370303489⟩,⟨27,9,10,10245370300889⟩]
private theorem at3200839 : Packed 3200839 :=
  packed_of_table table3200839 (by decide +kernel) ⟨p10245370303897,p10245370302679,p10245370303873,p10245370303879,p10245370182529,p10245370293419,p10245370303489,p10245370300889,True.intro⟩ (by decide +kernel)

theorem span3200839 {m : ℕ} (lo : 3200839 ≤ m) (hi : m < 3200861) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200839
  · simpa only [same] using at3200839
  · exact False.elim (no_prime_in_gap (start:=3200840) (ds:=[2,3,2,31,2,5,2,3,2,619,2,1733,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200861 : List Entry := [⟨2,4,2,10245511141319⟩,⟨3,15,10,10245511137689⟩,⟨11,21,4,10245511130377⟩,⟨27,13,9,10245511139959⟩,⟨2,5,8,10245511140877⟩,⟨3,18,11,10245511130819⟩,⟨11,7,12,10245511120583⟩,⟨27,22,3,10245511123633⟩]
private theorem at3200861 : Packed 3200861 :=
  packed_of_table table3200861 (by decide +kernel) ⟨p10245511141319,p10245511137689,p10245511130377,p10245511139959,p10245511140877,p10245511130819,p10245511120583,p10245511123633,True.intro⟩ (by decide +kernel)

theorem span3200861 {m : ℕ} (lo : 3200861 ≤ m) (hi : m < 3200881) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200861
  · simpa only [same] using at3200861
  · exact False.elim (no_prime_in_gap (start:=3200862) (ds:=[2,421,2,3,2,863,2,7,2,3,2,13,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3200881 : List Entry := [⟨2,2,4,10245639176153⟩,⟨3,13,6,10245639175867⟩,⟨11,12,7,10245639175859⟩,⟨27,18,10,10245639170579⟩,⟨2,10,5,10245639176083⟩,⟨3,15,2,10245639175553⟩,⟨11,3,8,10245639175729⟩,⟨27,5,12,10245639155447⟩]
private theorem at3200881 : Packed 3200881 :=
  packed_of_table table3200881 (by decide +kernel) ⟨p10245639176153,p10245639175867,p10245639175859,p10245639170579,p10245639176083,p10245639175553,p10245639175729,p10245639155447,True.intro⟩ (by decide +kernel)

theorem span3200881 {m : ℕ} (lo : 3200881 ≤ m) (hi : m < 3200891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200881
  · simpa only [same] using at3200881
  · exact False.elim (no_prime_in_gap (start:=3200882) (ds:=[2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200891 : List Entry := [⟨2,10,2,10245703193827⟩,⟨3,7,6,10245703193807⟩,⟨11,9,5,10245703193833⟩,⟨27,20,12,10245703166407⟩,⟨2,4,7,10245703193711⟩,⟨3,14,3,10245703193503⟩,⟨11,21,4,10245703182937⟩,⟨27,27,11,10245702989569⟩]
private theorem at3200891 : Packed 3200891 :=
  packed_of_table table3200891 (by decide +kernel) ⟨p10245703193827,p10245703193807,p10245703193833,p10245703166407,p10245703193711,p10245703193503,p10245703182937,p10245702989569,True.intro⟩ (by decide +kernel)

theorem span3200891 {m : ℕ} (lo : 3200891 ≤ m) (hi : m < 3200909) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200891
  · simpa only [same] using at3200891
  · exact False.elim (no_prime_in_gap (start:=3200892) (ds:=[2,71,2,3,2,7,2,13,2,3,2,97,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
