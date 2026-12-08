import Mathlib
import ThreePrime91079C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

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

theorem prime653 : Nat.Prime 653 := by
  apply prime_of_checked 653 2 [2,2,163] (by decide +kernel)
  · exact @power_one 653 2 (653-1) [false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 653)^((653-1)/2) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/2) [false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 653)^((653-1)/163) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/163) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime163,h163,True.intro⟩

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

theorem prime709 : Nat.Prime 709 := by
  apply prime_of_checked 709 2 [2,2,3,59] (by decide +kernel)
  · exact @power_one 709 2 (709-1) [false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 709)^((709-1)/2) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/2) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 709)^((709-1)/3) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/3) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 709)^((709-1)/59) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/59) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime59,h59,True.intro⟩

theorem prime751 : Nat.Prime 751 := by
  apply prime_of_checked 751 3 [2,3,5,5,5] (by decide +kernel)
  · exact @power_one 751 3 (751-1) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 751)^((751-1)/2) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/2) [true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 751)^((751-1)/3) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/3) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 751)^((751-1)/5) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/5) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

theorem prime773 : Nat.Prime 773 := by
  apply prime_of_checked 773 2 [2,2,193] (by decide +kernel)
  · exact @power_one 773 2 (773-1) [false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 773)^((773-1)/2) ≠ 1 :=
      @power_ne_one 773 2 ((773-1)/2) [false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (2 : ZMod 773)^((773-1)/193) ≠ 1 :=
      @power_ne_one 773 2 ((773-1)/193) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime193,h193,True.intro⟩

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

theorem prime797 : Nat.Prime 797 := by
  apply prime_of_checked 797 2 [2,2,199] (by decide +kernel)
  · exact @power_one 797 2 (797-1) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 797)^((797-1)/2) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/2) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 797)^((797-1)/199) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/199) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime199,h199,True.intro⟩

theorem prime809 : Nat.Prime 809 := by
  apply prime_of_checked 809 3 [2,2,2,101] (by decide +kernel)
  · exact @power_one 809 3 (809-1) [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 809)^((809-1)/2) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/2) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 809)^((809-1)/101) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/101) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime101,h101,True.intro⟩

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

theorem prime859 : Nat.Prime 859 := by
  apply prime_of_checked 859 2 [2,3,11,13] (by decide +kernel)
  · exact @power_one 859 2 (859-1) [false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 859)^((859-1)/2) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/2) [true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 859)^((859-1)/3) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/3) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 859)^((859-1)/11) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/11) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 859)^((859-1)/13) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/13) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime13,h13,True.intro⟩

theorem prime863 : Nat.Prime 863 := by
  apply prime_of_checked 863 5 [2,431] (by decide +kernel)
  · exact @power_one 863 5 (863-1) [false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 863)^((863-1)/2) ≠ 1 :=
      @power_ne_one 863 5 ((863-1)/2) [true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (5 : ZMod 863)^((863-1)/431) ≠ 1 :=
      @power_ne_one 863 5 ((863-1)/431) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime431,h431,True.intro⟩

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

theorem prime937 : Nat.Prime 937 := by
  apply prime_of_checked 937 5 [2,2,2,3,3,13] (by decide +kernel)
  · exact @power_one 937 5 (937-1) [false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 937)^((937-1)/2) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/2) [false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 937)^((937-1)/3) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/3) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 937)^((937-1)/13) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/13) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime13,h13,True.intro⟩

theorem prime947 : Nat.Prime 947 := by
  apply prime_of_checked 947 2 [2,11,43] (by decide +kernel)
  · exact @power_one 947 2 (947-1) [false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 947)^((947-1)/2) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/2) [true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 947)^((947-1)/11) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/11) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 947)^((947-1)/43) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/43) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime43,h43,True.intro⟩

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

theorem prime1097 : Nat.Prime 1097 := by
  apply prime_of_checked 1097 3 [2,2,2,137] (by decide +kernel)
  · exact @power_one 1097 3 (1097-1) [false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1097)^((1097-1)/2) ≠ 1 :=
      @power_ne_one 1097 3 ((1097-1)/2) [false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 1097)^((1097-1)/137) ≠ 1 :=
      @power_ne_one 1097 3 ((1097-1)/137) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime137,h137,True.intro⟩

theorem prime1103 : Nat.Prime 1103 := by
  apply prime_of_checked 1103 5 [2,19,29] (by decide +kernel)
  · exact @power_one 1103 5 (1103-1) [false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1103)^((1103-1)/2) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/2) [true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 1103)^((1103-1)/19) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/19) [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 1103)^((1103-1)/29) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/29) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime29,h29,True.intro⟩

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

theorem prime1181 : Nat.Prime 1181 := by
  apply prime_of_checked 1181 7 [2,2,5,59] (by decide +kernel)
  · exact @power_one 1181 7 (1181-1) [false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1181)^((1181-1)/2) ≠ 1 :=
      @power_ne_one 1181 7 ((1181-1)/2) [false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1181)^((1181-1)/5) ≠ 1 :=
      @power_ne_one 1181 7 ((1181-1)/5) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 1181)^((1181-1)/59) ≠ 1 :=
      @power_ne_one 1181 7 ((1181-1)/59) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime59,h59,True.intro⟩

theorem prime1193 : Nat.Prime 1193 := by
  apply prime_of_checked 1193 3 [2,2,2,149] (by decide +kernel)
  · exact @power_one 1193 3 (1193-1) [false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1193)^((1193-1)/2) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/2) [false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 1193)^((1193-1)/149) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/149) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime149,h149,True.intro⟩

theorem prime1201 : Nat.Prime 1201 := by
  apply prime_of_checked 1201 11 [2,2,2,2,3,5,5] (by decide +kernel)
  · exact @power_one 1201 11 (1201-1) [false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1201)^((1201-1)/2) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/2) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1201)^((1201-1)/3) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/3) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1201)^((1201-1)/5) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/5) [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,True.intro⟩

theorem prime1259 : Nat.Prime 1259 := by
  apply prime_of_checked 1259 2 [2,17,37] (by decide +kernel)
  · exact @power_one 1259 2 (1259-1) [false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1259)^((1259-1)/2) ≠ 1 :=
      @power_ne_one 1259 2 ((1259-1)/2) [true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1259)^((1259-1)/17) ≠ 1 :=
      @power_ne_one 1259 2 ((1259-1)/17) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 1259)^((1259-1)/37) ≠ 1 :=
      @power_ne_one 1259 2 ((1259-1)/37) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime37,h37,True.intro⟩

theorem prime1277 : Nat.Prime 1277 := by
  apply prime_of_checked 1277 2 [2,2,11,29] (by decide +kernel)
  · exact @power_one 1277 2 (1277-1) [false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1277)^((1277-1)/2) ≠ 1 :=
      @power_ne_one 1277 2 ((1277-1)/2) [false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1277)^((1277-1)/11) ≠ 1 :=
      @power_ne_one 1277 2 ((1277-1)/11) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1277)^((1277-1)/29) ≠ 1 :=
      @power_ne_one 1277 2 ((1277-1)/29) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime29,h29,True.intro⟩

theorem prime1297 : Nat.Prime 1297 := by
  apply prime_of_checked 1297 10 [2,2,2,2,3,3,3,3] (by decide +kernel)
  · exact @power_one 1297 10 (1297-1) [false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1297)^((1297-1)/2) ≠ 1 :=
      @power_ne_one 1297 10 ((1297-1)/2) [false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1297)^((1297-1)/3) ≠ 1 :=
      @power_ne_one 1297 10 ((1297-1)/3) [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime1303 : Nat.Prime 1303 := by
  apply prime_of_checked 1303 6 [2,3,7,31] (by decide +kernel)
  · exact @power_one 1303 6 (1303-1) [false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1303)^((1303-1)/2) ≠ 1 :=
      @power_ne_one 1303 6 ((1303-1)/2) [true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1303)^((1303-1)/3) ≠ 1 :=
      @power_ne_one 1303 6 ((1303-1)/3) [false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1303)^((1303-1)/7) ≠ 1 :=
      @power_ne_one 1303 6 ((1303-1)/7) [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (6 : ZMod 1303)^((1303-1)/31) ≠ 1 :=
      @power_ne_one 1303 6 ((1303-1)/31) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime31,h31,True.intro⟩

theorem prime1307 : Nat.Prime 1307 := by
  apply prime_of_checked 1307 2 [2,653] (by decide +kernel)
  · exact @power_one 1307 2 (1307-1) [false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1307)^((1307-1)/2) ≠ 1 :=
      @power_ne_one 1307 2 ((1307-1)/2) [true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h653 : (2 : ZMod 1307)^((1307-1)/653) ≠ 1 :=
      @power_ne_one 1307 2 ((1307-1)/653) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime653,h653,True.intro⟩

theorem prime1423 : Nat.Prime 1423 := by
  apply prime_of_checked 1423 3 [2,3,3,79] (by decide +kernel)
  · exact @power_one 1423 3 (1423-1) [false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1423)^((1423-1)/2) ≠ 1 :=
      @power_ne_one 1423 3 ((1423-1)/2) [true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1423)^((1423-1)/3) ≠ 1 :=
      @power_ne_one 1423 3 ((1423-1)/3) [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 1423)^((1423-1)/79) ≠ 1 :=
      @power_ne_one 1423 3 ((1423-1)/79) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime79,h79,True.intro⟩

theorem prime1459 : Nat.Prime 1459 := by
  apply prime_of_checked 1459 3 [2,3,3,3,3,3,3] (by decide +kernel)
  · exact @power_one 1459 3 (1459-1) [false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1459)^((1459-1)/2) ≠ 1 :=
      @power_ne_one 1459 3 ((1459-1)/2) [true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1459)^((1459-1)/3) ≠ 1 :=
      @power_ne_one 1459 3 ((1459-1)/3) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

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

theorem prime1567 : Nat.Prime 1567 := by
  apply prime_of_checked 1567 3 [2,3,3,3,29] (by decide +kernel)
  · exact @power_one 1567 3 (1567-1) [false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1567)^((1567-1)/2) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/2) [true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1567)^((1567-1)/3) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/3) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1567)^((1567-1)/29) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/29) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime1613 : Nat.Prime 1613 := by
  apply prime_of_checked 1613 3 [2,2,13,31] (by decide +kernel)
  · exact @power_one 1613 3 (1613-1) [false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1613)^((1613-1)/2) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/2) [false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1613)^((1613-1)/13) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/13) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1613)^((1613-1)/31) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/31) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime31,h31,True.intro⟩

end A154258.ThreePrime91079
