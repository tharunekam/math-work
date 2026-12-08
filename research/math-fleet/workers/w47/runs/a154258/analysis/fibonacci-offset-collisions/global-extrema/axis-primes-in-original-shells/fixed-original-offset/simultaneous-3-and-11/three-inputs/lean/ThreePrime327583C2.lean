import Mathlib
import ThreePrime327583C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime571 : Nat.Prime 571 := by
  apply prime_of_checked 571 3 [2,3,5,19] (by decide +kernel)
  · exact @power_one 571 3 (571-1) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 571)^((571-1)/2) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/2) [true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 571)^((571-1)/3) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/3) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 571)^((571-1)/5) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/5) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 571)^((571-1)/19) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/19) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19,h19,True.intro⟩

theorem prime599 : Nat.Prime 599 := by
  apply prime_of_checked 599 7 [2,13,23] (by decide +kernel)
  · exact @power_one 599 7 (599-1) [false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 599)^((599-1)/2) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/2) [true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 599)^((599-1)/13) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/13) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 599)^((599-1)/23) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/23) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime23,h23,True.intro⟩

theorem prime607 : Nat.Prime 607 := by
  apply prime_of_checked 607 3 [2,3,101] (by decide +kernel)
  · exact @power_one 607 3 (607-1) [false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 607)^((607-1)/2) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/2) [true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 607)^((607-1)/3) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/3) [false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 607)^((607-1)/101) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/101) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime101,h101,True.intro⟩

theorem prime617 : Nat.Prime 617 := by
  apply prime_of_checked 617 3 [2,2,2,7,11] (by decide +kernel)
  · exact @power_one 617 3 (617-1) [false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 617)^((617-1)/2) ≠ 1 :=
      @power_ne_one 617 3 ((617-1)/2) [false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 617)^((617-1)/7) ≠ 1 :=
      @power_ne_one 617 3 ((617-1)/7) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 617)^((617-1)/11) ≠ 1 :=
      @power_ne_one 617 3 ((617-1)/11) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime11,h11,True.intro⟩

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

theorem prime659 : Nat.Prime 659 := by
  apply prime_of_checked 659 2 [2,7,47] (by decide +kernel)
  · exact @power_one 659 2 (659-1) [false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 659)^((659-1)/2) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/2) [true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 659)^((659-1)/7) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/7) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 659)^((659-1)/47) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/47) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime47,h47,True.intro⟩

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

theorem prime719 : Nat.Prime 719 := by
  apply prime_of_checked 719 11 [2,359] (by decide +kernel)
  · exact @power_one 719 11 (719-1) [false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 719)^((719-1)/2) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/2) [true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (11 : ZMod 719)^((719-1)/359) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/359) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime359,h359,True.intro⟩

theorem prime739 : Nat.Prime 739 := by
  apply prime_of_checked 739 3 [2,3,3,41] (by decide +kernel)
  · exact @power_one 739 3 (739-1) [false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 739)^((739-1)/2) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/2) [true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 739)^((739-1)/3) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/3) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 739)^((739-1)/41) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/41) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime41,h41,True.intro⟩

theorem prime743 : Nat.Prime 743 := by
  apply prime_of_checked 743 5 [2,7,53] (by decide +kernel)
  · exact @power_one 743 5 (743-1) [false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 743)^((743-1)/2) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/2) [true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 743)^((743-1)/7) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/7) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 743)^((743-1)/53) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/53) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime53,h53,True.intro⟩

theorem prime757 : Nat.Prime 757 := by
  apply prime_of_checked 757 2 [2,2,3,3,3,7] (by decide +kernel)
  · exact @power_one 757 2 (757-1) [false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 757)^((757-1)/2) ≠ 1 :=
      @power_ne_one 757 2 ((757-1)/2) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 757)^((757-1)/3) ≠ 1 :=
      @power_ne_one 757 2 ((757-1)/3) [false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 757)^((757-1)/7) ≠ 1 :=
      @power_ne_one 757 2 ((757-1)/7) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

theorem prime787 : Nat.Prime 787 := by
  apply prime_of_checked 787 2 [2,3,131] (by decide +kernel)
  · exact @power_one 787 2 (787-1) [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 787)^((787-1)/2) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/2) [true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 787)^((787-1)/3) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/3) [false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 787)^((787-1)/131) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/131) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime131,h131,True.intro⟩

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

theorem prime883 : Nat.Prime 883 := by
  apply prime_of_checked 883 2 [2,3,3,7,7] (by decide +kernel)
  · exact @power_one 883 2 (883-1) [false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 883)^((883-1)/2) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/2) [true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 883)^((883-1)/3) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/3) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 883)^((883-1)/7) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/7) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,True.intro⟩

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

theorem prime971 : Nat.Prime 971 := by
  apply prime_of_checked 971 6 [2,5,97] (by decide +kernel)
  · exact @power_one 971 6 (971-1) [false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 971)^((971-1)/2) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/2) [true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 971)^((971-1)/5) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/5) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (6 : ZMod 971)^((971-1)/97) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/97) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime97,h97,True.intro⟩

theorem prime983 : Nat.Prime 983 := by
  apply prime_of_checked 983 5 [2,491] (by decide +kernel)
  · exact @power_one 983 5 (983-1) [false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 983)^((983-1)/2) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/2) [true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (5 : ZMod 983)^((983-1)/491) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/491) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime491,h491,True.intro⟩

theorem prime991 : Nat.Prime 991 := by
  apply prime_of_checked 991 6 [2,3,3,5,11] (by decide +kernel)
  · exact @power_one 991 6 (991-1) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 991)^((991-1)/2) ≠ 1 :=
      @power_ne_one 991 6 ((991-1)/2) [true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 991)^((991-1)/3) ≠ 1 :=
      @power_ne_one 991 6 ((991-1)/3) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 991)^((991-1)/5) ≠ 1 :=
      @power_ne_one 991 6 ((991-1)/5) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 991)^((991-1)/11) ≠ 1 :=
      @power_ne_one 991 6 ((991-1)/11) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime1013 : Nat.Prime 1013 := by
  apply prime_of_checked 1013 3 [2,2,11,23] (by decide +kernel)
  · exact @power_one 1013 3 (1013-1) [false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1013)^((1013-1)/2) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/2) [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1013)^((1013-1)/11) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/11) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 1013)^((1013-1)/23) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/23) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime23,h23,True.intro⟩

theorem prime1021 : Nat.Prime 1021 := by
  apply prime_of_checked 1021 10 [2,2,3,5,17] (by decide +kernel)
  · exact @power_one 1021 10 (1021-1) [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1021)^((1021-1)/2) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/2) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1021)^((1021-1)/3) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/3) [false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 1021)^((1021-1)/5) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/5) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 1021)^((1021-1)/17) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/17) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime17,h17,True.intro⟩

theorem prime1033 : Nat.Prime 1033 := by
  apply prime_of_checked 1033 5 [2,2,2,3,43] (by decide +kernel)
  · exact @power_one 1033 5 (1033-1) [false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1033)^((1033-1)/2) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/2) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1033)^((1033-1)/3) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/3) [false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 1033)^((1033-1)/43) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/43) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime43,h43,True.intro⟩

theorem prime1061 : Nat.Prime 1061 := by
  apply prime_of_checked 1061 2 [2,2,5,53] (by decide +kernel)
  · exact @power_one 1061 2 (1061-1) [false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1061)^((1061-1)/2) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/2) [false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1061)^((1061-1)/5) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/5) [false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 1061)^((1061-1)/53) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/53) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime53,h53,True.intro⟩

theorem prime1091 : Nat.Prime 1091 := by
  apply prime_of_checked 1091 2 [2,5,109] (by decide +kernel)
  · exact @power_one 1091 2 (1091-1) [false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1091)^((1091-1)/2) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/2) [true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1091)^((1091-1)/5) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/5) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 1091)^((1091-1)/109) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/109) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime109,h109,True.intro⟩

theorem prime1093 : Nat.Prime 1093 := by
  apply prime_of_checked 1093 5 [2,2,3,7,13] (by decide +kernel)
  · exact @power_one 1093 5 (1093-1) [false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1093)^((1093-1)/2) ≠ 1 :=
      @power_ne_one 1093 5 ((1093-1)/2) [false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1093)^((1093-1)/3) ≠ 1 :=
      @power_ne_one 1093 5 ((1093-1)/3) [false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 1093)^((1093-1)/7) ≠ 1 :=
      @power_ne_one 1093 5 ((1093-1)/7) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1093)^((1093-1)/13) ≠ 1 :=
      @power_ne_one 1093 5 ((1093-1)/13) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime13,h13,True.intro⟩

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

theorem prime1153 : Nat.Prime 1153 := by
  apply prime_of_checked 1153 5 [2,2,2,2,2,2,2,3,3] (by decide +kernel)
  · exact @power_one 1153 5 (1153-1) [false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1153)^((1153-1)/2) ≠ 1 :=
      @power_ne_one 1153 5 ((1153-1)/2) [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1153)^((1153-1)/3) ≠ 1 :=
      @power_ne_one 1153 5 ((1153-1)/3) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,True.intro⟩

theorem prime1213 : Nat.Prime 1213 := by
  apply prime_of_checked 1213 2 [2,2,3,101] (by decide +kernel)
  · exact @power_one 1213 2 (1213-1) [false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1213)^((1213-1)/2) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/2) [false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1213)^((1213-1)/3) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/3) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 1213)^((1213-1)/101) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/101) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime101,h101,True.intro⟩

theorem prime1217 : Nat.Prime 1217 := by
  apply prime_of_checked 1217 3 [2,2,2,2,2,2,19] (by decide +kernel)
  · exact @power_one 1217 3 (1217-1) [false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1217)^((1217-1)/2) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/2) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1217)^((1217-1)/19) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/19) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime19,h19,True.intro⟩

theorem prime1291 : Nat.Prime 1291 := by
  apply prime_of_checked 1291 2 [2,3,5,43] (by decide +kernel)
  · exact @power_one 1291 2 (1291-1) [false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1291)^((1291-1)/2) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/2) [true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1291)^((1291-1)/3) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/3) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1291)^((1291-1)/5) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/5) [false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1291)^((1291-1)/43) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/43) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime43,h43,True.intro⟩

theorem prime1319 : Nat.Prime 1319 := by
  apply prime_of_checked 1319 13 [2,659] (by decide +kernel)
  · exact @power_one 1319 13 (1319-1) [false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1319)^((1319-1)/2) ≠ 1 :=
      @power_ne_one 1319 13 ((1319-1)/2) [true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h659 : (13 : ZMod 1319)^((1319-1)/659) ≠ 1 :=
      @power_ne_one 1319 13 ((1319-1)/659) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime659,h659,True.intro⟩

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

theorem prime1409 : Nat.Prime 1409 := by
  apply prime_of_checked 1409 3 [2,2,2,2,2,2,2,11] (by decide +kernel)
  · exact @power_one 1409 3 (1409-1) [false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1409)^((1409-1)/2) ≠ 1 :=
      @power_ne_one 1409 3 ((1409-1)/2) [false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1409)^((1409-1)/11) ≠ 1 :=
      @power_ne_one 1409 3 ((1409-1)/11) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,True.intro⟩

theorem prime1439 : Nat.Prime 1439 := by
  apply prime_of_checked 1439 7 [2,719] (by decide +kernel)
  · exact @power_one 1439 7 (1439-1) [false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1439)^((1439-1)/2) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/2) [true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (7 : ZMod 1439)^((1439-1)/719) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/719) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime719,h719,True.intro⟩

theorem prime1447 : Nat.Prime 1447 := by
  apply prime_of_checked 1447 3 [2,3,241] (by decide +kernel)
  · exact @power_one 1447 3 (1447-1) [false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1447)^((1447-1)/2) ≠ 1 :=
      @power_ne_one 1447 3 ((1447-1)/2) [true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1447)^((1447-1)/3) ≠ 1 :=
      @power_ne_one 1447 3 ((1447-1)/3) [false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h241 : (3 : ZMod 1447)^((1447-1)/241) ≠ 1 :=
      @power_ne_one 1447 3 ((1447-1)/241) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime241,h241,True.intro⟩

theorem prime1471 : Nat.Prime 1471 := by
  apply prime_of_checked 1471 6 [2,3,5,7,7] (by decide +kernel)
  · exact @power_one 1471 6 (1471-1) [false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1471)^((1471-1)/2) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/2) [true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1471)^((1471-1)/3) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/3) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1471)^((1471-1)/5) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/5) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1471)^((1471-1)/7) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/7) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,True.intro⟩

end A154258.ThreePrime327583
