import Mathlib
import ThreePrime71503C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime577 : Nat.Prime 577 := by
  apply prime_of_checked 577 5 [2,2,2,2,2,2,3,3] (by decide +kernel)
  · exact @power_one 577 5 (577-1) [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 577)^((577-1)/2) ≠ 1 :=
      @power_ne_one 577 5 ((577-1)/2) [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 577)^((577-1)/3) ≠ 1 :=
      @power_ne_one 577 5 ((577-1)/3) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,True.intro⟩

theorem prime619 : Nat.Prime 619 := by
  apply prime_of_checked 619 2 [2,3,103] (by decide +kernel)
  · exact @power_one 619 2 (619-1) [false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 619)^((619-1)/2) ≠ 1 :=
      @power_ne_one 619 2 ((619-1)/2) [true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 619)^((619-1)/3) ≠ 1 :=
      @power_ne_one 619 2 ((619-1)/3) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 619)^((619-1)/103) ≠ 1 :=
      @power_ne_one 619 2 ((619-1)/103) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime103,h103,True.intro⟩

theorem prime641 : Nat.Prime 641 := by
  apply prime_of_checked 641 3 [2,2,2,2,2,2,2,5] (by decide +kernel)
  · exact @power_one 641 3 (641-1) [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 641)^((641-1)/2) ≠ 1 :=
      @power_ne_one 641 3 ((641-1)/2) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 641)^((641-1)/5) ≠ 1 :=
      @power_ne_one 641 3 ((641-1)/5) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,True.intro⟩

theorem prime643 : Nat.Prime 643 := by
  apply prime_of_checked 643 11 [2,3,107] (by decide +kernel)
  · exact @power_one 643 11 (643-1) [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 643)^((643-1)/2) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/2) [true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 643)^((643-1)/3) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/3) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 643)^((643-1)/107) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/107) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime107,h107,True.intro⟩

theorem prime647 : Nat.Prime 647 := by
  apply prime_of_checked 647 5 [2,17,19] (by decide +kernel)
  · exact @power_one 647 5 (647-1) [false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 647)^((647-1)/2) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/2) [true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 647)^((647-1)/17) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/17) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 647)^((647-1)/19) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/19) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime19,h19,True.intro⟩

theorem prime653 : Nat.Prime 653 := by
  apply prime_of_checked 653 2 [2,2,163] (by decide +kernel)
  · exact @power_one 653 2 (653-1) [false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 653)^((653-1)/2) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/2) [false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 653)^((653-1)/163) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/163) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime163,h163,True.intro⟩

theorem prime673 : Nat.Prime 673 := by
  apply prime_of_checked 673 5 [2,2,2,2,2,3,7] (by decide +kernel)
  · exact @power_one 673 5 (673-1) [false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 673)^((673-1)/2) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/2) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 673)^((673-1)/3) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/3) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 673)^((673-1)/7) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/7) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,True.intro⟩

theorem prime677 : Nat.Prime 677 := by
  apply prime_of_checked 677 2 [2,2,13,13] (by decide +kernel)
  · exact @power_one 677 2 (677-1) [false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 677)^((677-1)/2) ≠ 1 :=
      @power_ne_one 677 2 ((677-1)/2) [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 677)^((677-1)/13) ≠ 1 :=
      @power_ne_one 677 2 ((677-1)/13) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime13,h13,True.intro⟩

theorem prime691 : Nat.Prime 691 := by
  apply prime_of_checked 691 3 [2,3,5,23] (by decide +kernel)
  · exact @power_one 691 3 (691-1) [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 691)^((691-1)/2) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/2) [true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 691)^((691-1)/3) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/3) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 691)^((691-1)/5) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/5) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 691)^((691-1)/23) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/23) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime23,h23,True.intro⟩

theorem prime701 : Nat.Prime 701 := by
  apply prime_of_checked 701 2 [2,2,5,5,7] (by decide +kernel)
  · exact @power_one 701 2 (701-1) [false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 701)^((701-1)/2) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/2) [false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 701)^((701-1)/5) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/5) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 701)^((701-1)/7) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/7) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

theorem prime719 : Nat.Prime 719 := by
  apply prime_of_checked 719 11 [2,359] (by decide +kernel)
  · exact @power_one 719 11 (719-1) [false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 719)^((719-1)/2) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/2) [true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (11 : ZMod 719)^((719-1)/359) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/359) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime359,h359,True.intro⟩

theorem prime733 : Nat.Prime 733 := by
  apply prime_of_checked 733 6 [2,2,3,61] (by decide +kernel)
  · exact @power_one 733 6 (733-1) [false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 733)^((733-1)/2) ≠ 1 :=
      @power_ne_one 733 6 ((733-1)/2) [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 733)^((733-1)/3) ≠ 1 :=
      @power_ne_one 733 6 ((733-1)/3) [false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 733)^((733-1)/61) ≠ 1 :=
      @power_ne_one 733 6 ((733-1)/61) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime61,h61,True.intro⟩

theorem prime809 : Nat.Prime 809 := by
  apply prime_of_checked 809 3 [2,2,2,101] (by decide +kernel)
  · exact @power_one 809 3 (809-1) [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 809)^((809-1)/2) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/2) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 809)^((809-1)/101) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/101) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime101,h101,True.intro⟩

theorem prime811 : Nat.Prime 811 := by
  apply prime_of_checked 811 3 [2,3,3,3,3,5] (by decide +kernel)
  · exact @power_one 811 3 (811-1) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 811)^((811-1)/2) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/2) [true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 811)^((811-1)/3) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/3) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 811)^((811-1)/5) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/5) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime827 : Nat.Prime 827 := by
  apply prime_of_checked 827 2 [2,7,59] (by decide +kernel)
  · exact @power_one 827 2 (827-1) [false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 827)^((827-1)/2) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/2) [true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 827)^((827-1)/7) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/7) [false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 827)^((827-1)/59) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/59) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime59,h59,True.intro⟩

theorem prime829 : Nat.Prime 829 := by
  apply prime_of_checked 829 2 [2,2,3,3,23] (by decide +kernel)
  · exact @power_one 829 2 (829-1) [false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 829)^((829-1)/2) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/2) [false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 829)^((829-1)/3) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/3) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 829)^((829-1)/23) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/23) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime23,h23,True.intro⟩

theorem prime853 : Nat.Prime 853 := by
  apply prime_of_checked 853 2 [2,2,3,71] (by decide +kernel)
  · exact @power_one 853 2 (853-1) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 853)^((853-1)/2) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/2) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 853)^((853-1)/3) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/3) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 853)^((853-1)/71) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/71) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime71,h71,True.intro⟩

theorem prime857 : Nat.Prime 857 := by
  apply prime_of_checked 857 3 [2,2,2,107] (by decide +kernel)
  · exact @power_one 857 3 (857-1) [false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 857)^((857-1)/2) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/2) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 857)^((857-1)/107) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/107) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,True.intro⟩

theorem prime881 : Nat.Prime 881 := by
  apply prime_of_checked 881 3 [2,2,2,2,5,11] (by decide +kernel)
  · exact @power_one 881 3 (881-1) [false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 881)^((881-1)/2) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/2) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 881)^((881-1)/5) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/5) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 881)^((881-1)/11) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/11) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,True.intro⟩

theorem prime887 : Nat.Prime 887 := by
  apply prime_of_checked 887 5 [2,443] (by decide +kernel)
  · exact @power_one 887 5 (887-1) [false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 887)^((887-1)/2) ≠ 1 :=
      @power_ne_one 887 5 ((887-1)/2) [true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (5 : ZMod 887)^((887-1)/443) ≠ 1 :=
      @power_ne_one 887 5 ((887-1)/443) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime443,h443,True.intro⟩

theorem prime911 : Nat.Prime 911 := by
  apply prime_of_checked 911 17 [2,5,7,13] (by decide +kernel)
  · exact @power_one 911 17 (911-1) [false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 911)^((911-1)/2) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/2) [true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 911)^((911-1)/5) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/5) [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 911)^((911-1)/7) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/7) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 911)^((911-1)/13) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/13) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime13,h13,True.intro⟩

theorem prime919 : Nat.Prime 919 := by
  apply prime_of_checked 919 7 [2,3,3,3,17] (by decide +kernel)
  · exact @power_one 919 7 (919-1) [false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 919)^((919-1)/2) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/2) [true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 919)^((919-1)/3) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/3) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 919)^((919-1)/17) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/17) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

theorem prime953 : Nat.Prime 953 := by
  apply prime_of_checked 953 3 [2,2,2,7,17] (by decide +kernel)
  · exact @power_one 953 3 (953-1) [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 953)^((953-1)/2) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/2) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 953)^((953-1)/7) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/7) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 953)^((953-1)/17) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/17) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime17,h17,True.intro⟩

theorem prime977 : Nat.Prime 977 := by
  apply prime_of_checked 977 3 [2,2,2,2,61] (by decide +kernel)
  · exact @power_one 977 3 (977-1) [false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 977)^((977-1)/2) ≠ 1 :=
      @power_ne_one 977 3 ((977-1)/2) [false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 977)^((977-1)/61) ≠ 1 :=
      @power_ne_one 977 3 ((977-1)/61) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime61,h61,True.intro⟩

theorem prime983 : Nat.Prime 983 := by
  apply prime_of_checked 983 5 [2,491] (by decide +kernel)
  · exact @power_one 983 5 (983-1) [false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 983)^((983-1)/2) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/2) [true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (5 : ZMod 983)^((983-1)/491) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/491) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime491,h491,True.intro⟩

theorem prime997 : Nat.Prime 997 := by
  apply prime_of_checked 997 7 [2,2,3,83] (by decide +kernel)
  · exact @power_one 997 7 (997-1) [false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 997)^((997-1)/2) ≠ 1 :=
      @power_ne_one 997 7 ((997-1)/2) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 997)^((997-1)/3) ≠ 1 :=
      @power_ne_one 997 7 ((997-1)/3) [false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 997)^((997-1)/83) ≠ 1 :=
      @power_ne_one 997 7 ((997-1)/83) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime83,h83,True.intro⟩

theorem prime1031 : Nat.Prime 1031 := by
  apply prime_of_checked 1031 14 [2,5,103] (by decide +kernel)
  · exact @power_one 1031 14 (1031-1) [false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 1031)^((1031-1)/2) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/2) [true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 1031)^((1031-1)/5) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/5) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (14 : ZMod 1031)^((1031-1)/103) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/103) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime103,h103,True.intro⟩

theorem prime1039 : Nat.Prime 1039 := by
  apply prime_of_checked 1039 3 [2,3,173] (by decide +kernel)
  · exact @power_one 1039 3 (1039-1) [false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1039)^((1039-1)/2) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/2) [true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1039)^((1039-1)/3) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/3) [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (3 : ZMod 1039)^((1039-1)/173) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/173) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime173,h173,True.intro⟩

theorem prime1049 : Nat.Prime 1049 := by
  apply prime_of_checked 1049 3 [2,2,2,131] (by decide +kernel)
  · exact @power_one 1049 3 (1049-1) [false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1049)^((1049-1)/2) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/2) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 1049)^((1049-1)/131) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/131) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime131,h131,True.intro⟩

theorem prime1051 : Nat.Prime 1051 := by
  apply prime_of_checked 1051 7 [2,3,5,5,7] (by decide +kernel)
  · exact @power_one 1051 7 (1051-1) [false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1051)^((1051-1)/2) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/2) [true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1051)^((1051-1)/3) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/3) [false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1051)^((1051-1)/5) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/5) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 1051)^((1051-1)/7) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/7) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

theorem prime1109 : Nat.Prime 1109 := by
  apply prime_of_checked 1109 2 [2,2,277] (by decide +kernel)
  · exact @power_one 1109 2 (1109-1) [false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1109)^((1109-1)/2) ≠ 1 :=
      @power_ne_one 1109 2 ((1109-1)/2) [false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (2 : ZMod 1109)^((1109-1)/277) ≠ 1 :=
      @power_ne_one 1109 2 ((1109-1)/277) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime277,h277,True.intro⟩

theorem prime1151 : Nat.Prime 1151 := by
  apply prime_of_checked 1151 17 [2,5,5,23] (by decide +kernel)
  · exact @power_one 1151 17 (1151-1) [false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 1151)^((1151-1)/2) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/2) [true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 1151)^((1151-1)/5) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/5) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (17 : ZMod 1151)^((1151-1)/23) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/23) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime23,h23,True.intro⟩

theorem prime1193 : Nat.Prime 1193 := by
  apply prime_of_checked 1193 3 [2,2,2,149] (by decide +kernel)
  · exact @power_one 1193 3 (1193-1) [false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1193)^((1193-1)/2) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/2) [false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 1193)^((1193-1)/149) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/149) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime149,h149,True.intro⟩

theorem prime1223 : Nat.Prime 1223 := by
  apply prime_of_checked 1223 5 [2,13,47] (by decide +kernel)
  · exact @power_one 1223 5 (1223-1) [false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1223)^((1223-1)/2) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/2) [true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1223)^((1223-1)/13) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/13) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 1223)^((1223-1)/47) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/47) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime47,h47,True.intro⟩

theorem prime1229 : Nat.Prime 1229 := by
  apply prime_of_checked 1229 2 [2,2,307] (by decide +kernel)
  · exact @power_one 1229 2 (1229-1) [false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1229)^((1229-1)/2) ≠ 1 :=
      @power_ne_one 1229 2 ((1229-1)/2) [false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 1229)^((1229-1)/307) ≠ 1 :=
      @power_ne_one 1229 2 ((1229-1)/307) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime307,h307,True.intro⟩

theorem prime1249 : Nat.Prime 1249 := by
  apply prime_of_checked 1249 7 [2,2,2,2,2,3,13] (by decide +kernel)
  · exact @power_one 1249 7 (1249-1) [false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1249)^((1249-1)/2) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/2) [false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1249)^((1249-1)/3) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/3) [false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 1249)^((1249-1)/13) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/13) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,True.intro⟩

theorem prime1283 : Nat.Prime 1283 := by
  apply prime_of_checked 1283 2 [2,641] (by decide +kernel)
  · exact @power_one 1283 2 (1283-1) [false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1283)^((1283-1)/2) ≠ 1 :=
      @power_ne_one 1283 2 ((1283-1)/2) [true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h641 : (2 : ZMod 1283)^((1283-1)/641) ≠ 1 :=
      @power_ne_one 1283 2 ((1283-1)/641) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime641,h641,True.intro⟩

theorem prime1321 : Nat.Prime 1321 := by
  apply prime_of_checked 1321 13 [2,2,2,3,5,11] (by decide +kernel)
  · exact @power_one 1321 13 (1321-1) [false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1321)^((1321-1)/2) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/2) [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 1321)^((1321-1)/3) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/3) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 1321)^((1321-1)/5) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/5) [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 1321)^((1321-1)/11) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/11) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime1361 : Nat.Prime 1361 := by
  apply prime_of_checked 1361 3 [2,2,2,2,5,17] (by decide +kernel)
  · exact @power_one 1361 3 (1361-1) [false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1361)^((1361-1)/2) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/2) [false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1361)^((1361-1)/5) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/5) [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 1361)^((1361-1)/17) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/17) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime17,h17,True.intro⟩

theorem prime1429 : Nat.Prime 1429 := by
  apply prime_of_checked 1429 6 [2,2,3,7,17] (by decide +kernel)
  · exact @power_one 1429 6 (1429-1) [false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1429)^((1429-1)/2) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/2) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1429)^((1429-1)/3) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/3) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1429)^((1429-1)/7) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/7) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 1429)^((1429-1)/17) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/17) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime17,h17,True.intro⟩

end A154258.ThreePrime71503
