import AdjacentEightKernel
import Adj3200001X3220000P265

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210551 : List Entry := [⟨2,5,4,10307637723589⟩,⟨3,7,6,10307637723527⟩,⟨11,20,3,10307637716843⟩,⟨27,6,7,10307637723451⟩,⟨2,22,8,10307637705451⟩,⟨3,14,9,10307637722071⟩,⟨11,9,11,10307637715657⟩,⟨27,18,5,10307637721019⟩]
private theorem at3210551 : Packed 3210551 :=
  packed_of_table table3210551 (by decide +kernel) ⟨p10307637723589,p10307637723527,p10307637716843,p10307637723451,p10307637705451,p10307637722071,p10307637715657,p10307637721019,True.intro⟩ (by decide +kernel)

theorem span3210551 {m : ℕ} (lo : 3210551 ≤ m) (hi : m < 3210553) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210551
  · simpa only [same] using at3210551
  · exact False.elim (no_prime_in_gap (start:=3210552) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3210553 : List Entry := [⟨2,2,8,10307650565369⟩,⟨3,9,2,10307650565777⟩,⟨11,4,6,10307650565753⟩,⟨27,11,3,10307650565743⟩,⟨2,25,4,10307650490777⟩,⟨3,18,10,10307650560203⟩,⟨11,10,12,10307650545029⟩,⟨27,21,11,10307650546969⟩]
private theorem at3210553 : Packed 3210553 :=
  packed_of_table table3210553 (by decide +kernel) ⟨p10307650565369,p10307650565777,p10307650565753,p10307650565743,p10307650490777,p10307650560203,p10307650545029,p10307650546969,True.intro⟩ (by decide +kernel)

theorem span3210553 {m : ℕ} (lo : 3210553 ≤ m) (hi : m < 3210583) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210553
  · simpa only [same] using at3210553
  · exact False.elim (no_prime_in_gap (start:=3210554) (ds:=[2,3,2,7,2,11,2,3,2,19,2,5,2,3,2,17,2,7,2,3,2,5,2,31,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3210583 : List Entry := [⟨2,16,2,10307843198903⟩,⟨3,5,3,10307843199883⟩,⟨11,2,9,10307843198743⟩,⟨27,6,10,10307843196883⟩,⟨2,19,8,10307843195269⟩,⟨3,18,11,10307843189387⟩,⟨11,17,6,10307843198239⟩,⟨27,21,4,10307843188961⟩]
private theorem at3210583 : Packed 3210583 :=
  packed_of_table table3210583 (by decide +kernel) ⟨p10307843198903,p10307843199883,p10307843198743,p10307843196883,p10307843195269,p10307843189387,p10307843198239,p10307843188961,True.intro⟩ (by decide +kernel)

theorem span3210583 {m : ℕ} (lo : 3210583 ≤ m) (hi : m < 3210589) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210583
  · simpa only [same] using at3210583
  · exact False.elim (no_prime_in_gap (start:=3210584) (ds:=[2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)

private def table3210589 : List Entry := [⟨2,2,5,10307881726897⟩,⟨3,6,4,10307881726907⟩,⟨11,10,3,10307881726873⟩,⟨27,13,6,10307881726651⟩,⟨2,8,7,10307881726733⟩,⟨3,21,2,10307881715977⟩,⟨11,12,11,10307881718867⟩,⟨27,11,9,10307881725703⟩]
private theorem at3210589 : Packed 3210589 :=
  packed_of_table table3210589 (by decide +kernel) ⟨p10307881726897,p10307881726907,p10307881726873,p10307881726651,p10307881726733,p10307881715977,p10307881718867,p10307881725703,True.intro⟩ (by decide +kernel)

theorem span3210589 {m : ℕ} (lo : 3210589 ≤ m) (hi : m < 3210607) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210589
  · simpa only [same] using at3210589
  · exact False.elim (no_prime_in_gap (start:=3210590) (ds:=[2,3,2,23,2,5,2,3,2,7,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210607 : List Entry := [⟨2,7,4,10307997308429⟩,⟨3,10,6,10307997308333⟩,⟨11,15,2,10307997307849⟩,⟨27,19,3,10307997304291⟩,⟨2,17,5,10307997306829⟩,⟨3,3,8,10307997308009⟩,⟨11,20,9,10307997300539⟩,⟨27,21,7,10307997297361⟩]
private theorem at3210607 : Packed 3210607 :=
  packed_of_table table3210607 (by decide +kernel) ⟨p10307997308429,p10307997308333,p10307997307849,p10307997304291,p10307997306829,p10307997308009,p10307997300539,p10307997297361,True.intro⟩ (by decide +kernel)

theorem span3210607 {m : ℕ} (lo : 3210607 ≤ m) (hi : m < 3210629) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210607
  · simpa only [same] using at3210607
  · exact False.elim (no_prime_in_gap (start:=3210608) (ds:=[2,3,2,163,2,7,2,3,2,47,2,29,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210629 : List Entry := [⟨2,4,2,10308138575639⟩,⟨3,6,4,10308138575627⟩,⟨11,9,5,10308138575593⟩,⟨27,5,9,10308138574507⟩,⟨2,23,10,10308138543961⟩,⟨3,11,3,10308138575551⟩,⟨11,10,6,10308138575533⟩,⟨27,21,8,10308138564281⟩]
private theorem at3210629 : Packed 3210629 :=
  packed_of_table table3210629 (by decide +kernel) ⟨p10308138575639,p10308138575627,p10308138575593,p10308138574507,p10308138543961,p10308138575551,p10308138575533,p10308138564281,True.intro⟩ (by decide +kernel)

theorem span3210629 {m : ℕ} (lo : 3210629 ≤ m) (hi : m < 3210631) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210629
  · simpa only [same] using at3210629
  · exact False.elim (no_prime_in_gap (start:=3210630) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3210631 : List Entry := [⟨2,2,5,10308151418137⟩,⟨3,14,6,10308151417723⟩,⟨11,12,2,10308151418027⟩,⟨27,9,11,10308151410233⟩,⟨2,10,8,10308151417667⟩,⟨3,3,10,10308151415137⟩,⟨11,15,7,10308151417393⟩,⟨27,4,12,10308151397449⟩]
private theorem at3210631 : Packed 3210631 :=
  packed_of_table table3210631 (by decide +kernel) ⟨p10308151418137,p10308151417723,p10308151418027,p10308151410233,p10308151417667,p10308151415137,p10308151417393,p10308151397449,True.intro⟩ (by decide +kernel)

theorem span3210631 {m : ℕ} (lo : 3210631 ≤ m) (hi : m < 3210643) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210631
  · simpa only [same] using at3210631
  · exact False.elim (no_prime_in_gap (start:=3210632) (ds:=[2,3,2,5,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3210643 : List Entry := [⟨2,7,7,10308228473269⟩,⟨3,5,3,10308228473443⟩,⟨11,20,9,10308228465539⟩,⟨27,15,10,10308228469841⟩,⟨2,4,11,10308228465527⟩,⟨3,6,5,10308228473419⟩,⟨11,21,8,10308228462073⟩,⟨27,8,12,10308228452719⟩]
private theorem at3210643 : Packed 3210643 :=
  packed_of_table table3210643 (by decide +kernel) ⟨p10308228473269,p10308228473443,p10308228465539,p10308228469841,p10308228465527,p10308228473419,p10308228462073,p10308228452719,True.intro⟩ (by decide +kernel)

theorem span3210643 {m : ℕ} (lo : 3210643 ≤ m) (hi : m < 3210653) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210643
  · simpa only [same] using at3210643
  · exact False.elim (no_prime_in_gap (start:=3210644) (ds:=[2,3,2,11,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210653 : List Entry := [⟨2,7,4,10308292686389⟩,⟨3,14,3,10308292686031⟩,⟨11,15,13,10308292631521⟩,⟨27,18,10,10308292680827⟩,⟨2,13,8,10308292685737⟩,⟨3,17,6,10308292684751⟩,⟨11,2,15,10308292314319⟩,⟨27,3,11,10308292678513⟩]
private theorem at3210653 : Packed 3210653 :=
  packed_of_table table3210653 (by decide +kernel) ⟨p10308292686389,p10308292686031,p10308292631521,p10308292680827,p10308292685737,p10308292684751,p10308292314319,p10308292678513,True.intro⟩ (by decide +kernel)

theorem span3210653 {m : ℕ} (lo : 3210653 ≤ m) (hi : m < 3210661) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210653
  · simpa only [same] using at3210653
  · exact False.elim (no_prime_in_gap (start:=3210654) (ds:=[2,5,2,3,2,761,2]) (by decide +kernel) (by omega) hi prime)

private def table3210661 : List Entry := [⟨2,4,2,10308344056919⟩,⟨3,6,5,10308344056891⟩,⟨11,2,6,10308344056867⟩,⟨27,9,11,10308344048993⟩,⟨2,10,8,10308344056427⟩,⟨3,17,3,10308344055323⟩,⟨11,14,12,10308344035819⟩,⟨27,27,7,10308343860361⟩]
private theorem at3210661 : Packed 3210661 :=
  packed_of_table table3210661 (by decide +kernel) ⟨p10308344056919,p10308344056891,p10308344056867,p10308344048993,p10308344056427,p10308344055323,p10308344035819,p10308343860361,True.intro⟩ (by decide +kernel)

theorem span3210661 {m : ℕ} (lo : 3210661 ≤ m) (hi : m < 3210667) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210661
  · simpa only [same] using at3210661
  · exact False.elim (no_prime_in_gap (start:=3210662) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
