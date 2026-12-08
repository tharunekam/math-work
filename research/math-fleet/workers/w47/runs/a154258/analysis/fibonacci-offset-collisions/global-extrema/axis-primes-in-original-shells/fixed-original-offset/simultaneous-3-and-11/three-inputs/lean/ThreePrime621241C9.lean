import Mathlib
import ThreePrime621241C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime362427797 : Nat.Prime 362427797 := by
  apply prime_of_checked 362427797 2 [2,2,59,59,26029] (by decide +kernel)
  · exact @power_one 362427797 2 (362427797-1) [false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 362427797)^((362427797-1)/2) ≠ 1 :=
      @power_ne_one 362427797 2 ((362427797-1)/2) [false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 362427797)^((362427797-1)/59) ≠ 1 :=
      @power_ne_one 362427797 2 ((362427797-1)/59) [false,false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h26029 : (2 : ZMod 362427797)^((362427797-1)/26029) ≠ 1 :=
      @power_ne_one 362427797 2 ((362427797-1)/26029) [false,false,true,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime59,h59,prime59,h59,prime26029,h26029,True.intro⟩

theorem prime388406861 : Nat.Prime 388406861 := by
  apply prime_of_checked 388406861 2 [2,2,5,29,669667] (by decide +kernel)
  · exact @power_one 388406861 2 (388406861-1) [false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 388406861)^((388406861-1)/2) ≠ 1 :=
      @power_ne_one 388406861 2 ((388406861-1)/2) [false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 388406861)^((388406861-1)/5) ≠ 1 :=
      @power_ne_one 388406861 2 ((388406861-1)/5) [false,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 388406861)^((388406861-1)/29) ≠ 1 :=
      @power_ne_one 388406861 2 ((388406861-1)/29) [false,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h669667 : (2 : ZMod 388406861)^((388406861-1)/669667) ≠ 1 :=
      @power_ne_one 388406861 2 ((388406861-1)/669667) [false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime29,h29,prime669667,h669667,True.intro⟩

theorem prime399199483 : Nat.Prime 399199483 := by
  apply prime_of_checked 399199483 5 [2,3,3,3,11,47,79,181] (by decide +kernel)
  · exact @power_one 399199483 5 (399199483-1) [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 399199483)^((399199483-1)/2) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/2) [true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 399199483)^((399199483-1)/3) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/3) [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 399199483)^((399199483-1)/11) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/11) [false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 399199483)^((399199483-1)/47) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/47) [false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 399199483)^((399199483-1)/79) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/79) [false,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 399199483)^((399199483-1)/181) ≠ 1 :=
      @power_ne_one 399199483 5 ((399199483-1)/181) [false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime11,h11,prime47,h47,prime79,h79,prime181,h181,True.intro⟩

theorem prime415813129 : Nat.Prime 415813129 := by
  apply prime_of_checked 415813129 11 [2,2,2,3,107,161921] (by decide +kernel)
  · exact @power_one 415813129 11 (415813129-1) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 415813129)^((415813129-1)/2) ≠ 1 :=
      @power_ne_one 415813129 11 ((415813129-1)/2) [false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 415813129)^((415813129-1)/3) ≠ 1 :=
      @power_ne_one 415813129 11 ((415813129-1)/3) [false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 415813129)^((415813129-1)/107) ≠ 1 :=
      @power_ne_one 415813129 11 ((415813129-1)/107) [false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h161921 : (11 : ZMod 415813129)^((415813129-1)/161921) ≠ 1 :=
      @power_ne_one 415813129 11 ((415813129-1)/161921) [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime107,h107,prime161921,h161921,True.intro⟩

theorem prime643074697 : Nat.Prime 643074697 := by
  apply prime_of_checked 643074697 5 [2,2,2,3,3,11,569,1427] (by decide +kernel)
  · exact @power_one 643074697 5 (643074697-1) [false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 643074697)^((643074697-1)/2) ≠ 1 :=
      @power_ne_one 643074697 5 ((643074697-1)/2) [false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 643074697)^((643074697-1)/3) ≠ 1 :=
      @power_ne_one 643074697 5 ((643074697-1)/3) [false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 643074697)^((643074697-1)/11) ≠ 1 :=
      @power_ne_one 643074697 5 ((643074697-1)/11) [false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h569 : (5 : ZMod 643074697)^((643074697-1)/569) ≠ 1 :=
      @power_ne_one 643074697 5 ((643074697-1)/569) [false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1427 : (5 : ZMod 643074697)^((643074697-1)/1427) ≠ 1 :=
      @power_ne_one 643074697 5 ((643074697-1)/1427) [false,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime569,h569,prime1427,h1427,True.intro⟩

theorem prime669093389 : Nat.Prime 669093389 := by
  apply prime_of_checked 669093389 2 [2,2,5953,28099] (by decide +kernel)
  · exact @power_one 669093389 2 (669093389-1) [false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 669093389)^((669093389-1)/2) ≠ 1 :=
      @power_ne_one 669093389 2 ((669093389-1)/2) [false,true,true,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5953 : (2 : ZMod 669093389)^((669093389-1)/5953) ≠ 1 :=
      @power_ne_one 669093389 2 ((669093389-1)/5953) [false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h28099 : (2 : ZMod 669093389)^((669093389-1)/28099) ≠ 1 :=
      @power_ne_one 669093389 2 ((669093389-1)/28099) [false,false,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5953,h5953,prime28099,h28099,True.intro⟩

theorem prime674952799 : Nat.Prime 674952799 := by
  apply prime_of_checked 674952799 3 [2,3,13,8653241] (by decide +kernel)
  · exact @power_one 674952799 3 (674952799-1) [false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 674952799)^((674952799-1)/2) ≠ 1 :=
      @power_ne_one 674952799 3 ((674952799-1)/2) [true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 674952799)^((674952799-1)/3) ≠ 1 :=
      @power_ne_one 674952799 3 ((674952799-1)/3) [false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 674952799)^((674952799-1)/13) ≠ 1 :=
      @power_ne_one 674952799 3 ((674952799-1)/13) [false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8653241 : (3 : ZMod 674952799)^((674952799-1)/8653241) ≠ 1 :=
      @power_ne_one 674952799 3 ((674952799-1)/8653241) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime8653241,h8653241,True.intro⟩

theorem prime821149739 : Nat.Prime 821149739 := by
  apply prime_of_checked 821149739 2 [2,379,1083311] (by decide +kernel)
  · exact @power_one 821149739 2 (821149739-1) [false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 821149739)^((821149739-1)/2) ≠ 1 :=
      @power_ne_one 821149739 2 ((821149739-1)/2) [true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 821149739)^((821149739-1)/379) ≠ 1 :=
      @power_ne_one 821149739 2 ((821149739-1)/379) [false,true,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1083311 : (2 : ZMod 821149739)^((821149739-1)/1083311) ≠ 1 :=
      @power_ne_one 821149739 2 ((821149739-1)/1083311) [false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime379,h379,prime1083311,h1083311,True.intro⟩

theorem prime877129217 : Nat.Prime 877129217 := by
  apply prime_of_checked 877129217 3 [2,2,2,2,2,2,2,2,2,857,1999] (by decide +kernel)
  · exact @power_one 877129217 3 (877129217-1) [false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 877129217)^((877129217-1)/2) ≠ 1 :=
      @power_ne_one 877129217 3 ((877129217-1)/2) [false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h857 : (3 : ZMod 877129217)^((877129217-1)/857) ≠ 1 :=
      @power_ne_one 877129217 3 ((877129217-1)/857) [false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1999 : (3 : ZMod 877129217)^((877129217-1)/1999) ≠ 1 :=
      @power_ne_one 877129217 3 ((877129217-1)/1999) [false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime857,h857,prime1999,h1999,True.intro⟩

theorem prime889263533 : Nat.Prime 889263533 := by
  apply prime_of_checked 889263533 2 [2,2,222315883] (by decide +kernel)
  · exact @power_one 889263533 2 (889263533-1) [false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 889263533)^((889263533-1)/2) ≠ 1 :=
      @power_ne_one 889263533 2 ((889263533-1)/2) [false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h222315883 : (2 : ZMod 889263533)^((889263533-1)/222315883) ≠ 1 :=
      @power_ne_one 889263533 2 ((889263533-1)/222315883) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime222315883,h222315883,True.intro⟩

theorem prime1131879817 : Nat.Prime 1131879817 := by
  apply prime_of_checked 1131879817 10 [2,2,2,3,3,15720553] (by decide +kernel)
  · exact @power_one 1131879817 10 (1131879817-1) [false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1131879817)^((1131879817-1)/2) ≠ 1 :=
      @power_ne_one 1131879817 10 ((1131879817-1)/2) [false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1131879817)^((1131879817-1)/3) ≠ 1 :=
      @power_ne_one 1131879817 10 ((1131879817-1)/3) [false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15720553 : (10 : ZMod 1131879817)^((1131879817-1)/15720553) ≠ 1 :=
      @power_ne_one 1131879817 10 ((1131879817-1)/15720553) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime15720553,h15720553,True.intro⟩

theorem prime1148579473 : Nat.Prime 1148579473 := by
  apply prime_of_checked 1148579473 5 [2,2,2,2,3,1049,22811] (by decide +kernel)
  · exact @power_one 1148579473 5 (1148579473-1) [false,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1148579473)^((1148579473-1)/2) ≠ 1 :=
      @power_ne_one 1148579473 5 ((1148579473-1)/2) [false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1148579473)^((1148579473-1)/3) ≠ 1 :=
      @power_ne_one 1148579473 5 ((1148579473-1)/3) [false,false,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (5 : ZMod 1148579473)^((1148579473-1)/1049) ≠ 1 :=
      @power_ne_one 1148579473 5 ((1148579473-1)/1049) [false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22811 : (5 : ZMod 1148579473)^((1148579473-1)/22811) ≠ 1 :=
      @power_ne_one 1148579473 5 ((1148579473-1)/22811) [false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1049,h1049,prime22811,h22811,True.intro⟩

theorem prime1321363171 : Nat.Prime 1321363171 := by
  apply prime_of_checked 1321363171 2 [2,3,3,5,19,41,47,401] (by decide +kernel)
  · exact @power_one 1321363171 2 (1321363171-1) [false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1321363171)^((1321363171-1)/2) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/2) [true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1321363171)^((1321363171-1)/3) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/3) [false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1321363171)^((1321363171-1)/5) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/5) [false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1321363171)^((1321363171-1)/19) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/19) [false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 1321363171)^((1321363171-1)/41) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/41) [false,true,false,false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 1321363171)^((1321363171-1)/47) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/47) [false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h401 : (2 : ZMod 1321363171)^((1321363171-1)/401) ≠ 1 :=
      @power_ne_one 1321363171 2 ((1321363171-1)/401) [false,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,prime41,h41,prime47,h47,prime401,h401,True.intro⟩

theorem prime1998906619 : Nat.Prime 1998906619 := by
  apply prime_of_checked 1998906619 10 [2,3,333151103] (by decide +kernel)
  · exact @power_one 1998906619 10 (1998906619-1) [false,true,false,true,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1998906619)^((1998906619-1)/2) ≠ 1 :=
      @power_ne_one 1998906619 10 ((1998906619-1)/2) [true,false,true,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1998906619)^((1998906619-1)/3) ≠ 1 :=
      @power_ne_one 1998906619 10 ((1998906619-1)/3) [false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h333151103 : (10 : ZMod 1998906619)^((1998906619-1)/333151103) ≠ 1 :=
      @power_ne_one 1998906619 10 ((1998906619-1)/333151103) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime333151103,h333151103,True.intro⟩

theorem prime3437833073 : Nat.Prime 3437833073 := by
  apply prime_of_checked 3437833073 3 [2,2,2,2,29,29,255487] (by decide +kernel)
  · exact @power_one 3437833073 3 (3437833073-1) [false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3437833073)^((3437833073-1)/2) ≠ 1 :=
      @power_ne_one 3437833073 3 ((3437833073-1)/2) [false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 3437833073)^((3437833073-1)/29) ≠ 1 :=
      @power_ne_one 3437833073 3 ((3437833073-1)/29) [false,false,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h255487 : (3 : ZMod 3437833073)^((3437833073-1)/255487) ≠ 1 :=
      @power_ne_one 3437833073 3 ((3437833073-1)/255487) [false,false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime29,h29,prime255487,h255487,True.intro⟩

theorem prime3538553917 : Nat.Prime 3538553917 := by
  apply prime_of_checked 3538553917 2 [2,2,3,149,1979057] (by decide +kernel)
  · exact @power_one 3538553917 2 (3538553917-1) [false,false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3538553917)^((3538553917-1)/2) ≠ 1 :=
      @power_ne_one 3538553917 2 ((3538553917-1)/2) [false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3538553917)^((3538553917-1)/3) ≠ 1 :=
      @power_ne_one 3538553917 2 ((3538553917-1)/3) [false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 3538553917)^((3538553917-1)/149) ≠ 1 :=
      @power_ne_one 3538553917 2 ((3538553917-1)/149) [false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1979057 : (2 : ZMod 3538553917)^((3538553917-1)/1979057) ≠ 1 :=
      @power_ne_one 3538553917 2 ((3538553917-1)/1979057) [false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime149,h149,prime1979057,h1979057,True.intro⟩

theorem prime4947953519 : Nat.Prime 4947953519 := by
  apply prime_of_checked 4947953519 11 [2,743,3329713] (by decide +kernel)
  · exact @power_one 4947953519 11 (4947953519-1) [false,true,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 4947953519)^((4947953519-1)/2) ≠ 1 :=
      @power_ne_one 4947953519 11 ((4947953519-1)/2) [true,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h743 : (11 : ZMod 4947953519)^((4947953519-1)/743) ≠ 1 :=
      @power_ne_one 4947953519 11 ((4947953519-1)/743) [false,true,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3329713 : (11 : ZMod 4947953519)^((4947953519-1)/3329713) ≠ 1 :=
      @power_ne_one 4947953519 11 ((4947953519-1)/3329713) [false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime743,h743,prime3329713,h3329713,True.intro⟩

theorem prime7144823033 : Nat.Prime 7144823033 := by
  apply prime_of_checked 7144823033 3 [2,2,2,29,661,46591] (by decide +kernel)
  · exact @power_one 7144823033 3 (7144823033-1) [false,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7144823033)^((7144823033-1)/2) ≠ 1 :=
      @power_ne_one 7144823033 3 ((7144823033-1)/2) [false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 7144823033)^((7144823033-1)/29) ≠ 1 :=
      @power_ne_one 7144823033 3 ((7144823033-1)/29) [false,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h661 : (3 : ZMod 7144823033)^((7144823033-1)/661) ≠ 1 :=
      @power_ne_one 7144823033 3 ((7144823033-1)/661) [false,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h46591 : (3 : ZMod 7144823033)^((7144823033-1)/46591) ≠ 1 :=
      @power_ne_one 7144823033 3 ((7144823033-1)/46591) [false,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime661,h661,prime46591,h46591,True.intro⟩

theorem prime9139359871 : Nat.Prime 9139359871 := by
  apply prime_of_checked 9139359871 6 [2,3,3,3,5,33849481] (by decide +kernel)
  · exact @power_one 9139359871 6 (9139359871-1) [false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 9139359871)^((9139359871-1)/2) ≠ 1 :=
      @power_ne_one 9139359871 6 ((9139359871-1)/2) [true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 9139359871)^((9139359871-1)/3) ≠ 1 :=
      @power_ne_one 9139359871 6 ((9139359871-1)/3) [false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 9139359871)^((9139359871-1)/5) ≠ 1 :=
      @power_ne_one 9139359871 6 ((9139359871-1)/5) [false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h33849481 : (6 : ZMod 9139359871)^((9139359871-1)/33849481) ≠ 1 :=
      @power_ne_one 9139359871 6 ((9139359871-1)/33849481) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime33849481,h33849481,True.intro⟩

theorem prime12864679283 : Nat.Prime 12864679283 := by
  apply prime_of_checked 12864679283 2 [2,7,13,70685051] (by decide +kernel)
  · exact @power_one 12864679283 2 (12864679283-1) [false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12864679283)^((12864679283-1)/2) ≠ 1 :=
      @power_ne_one 12864679283 2 ((12864679283-1)/2) [true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 12864679283)^((12864679283-1)/7) ≠ 1 :=
      @power_ne_one 12864679283 2 ((12864679283-1)/7) [false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 12864679283)^((12864679283-1)/13) ≠ 1 :=
      @power_ne_one 12864679283 2 ((12864679283-1)/13) [false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h70685051 : (2 : ZMod 12864679283)^((12864679283-1)/70685051) ≠ 1 :=
      @power_ne_one 12864679283 2 ((12864679283-1)/70685051) [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime13,h13,prime70685051,h70685051,True.intro⟩

theorem prime14876333321 : Nat.Prime 14876333321 := by
  apply prime_of_checked 14876333321 3 [2,2,2,5,31,43,279001] (by decide +kernel)
  · exact @power_one 14876333321 3 (14876333321-1) [false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 14876333321)^((14876333321-1)/2) ≠ 1 :=
      @power_ne_one 14876333321 3 ((14876333321-1)/2) [false,false,true,false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 14876333321)^((14876333321-1)/5) ≠ 1 :=
      @power_ne_one 14876333321 3 ((14876333321-1)/5) [false,false,false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 14876333321)^((14876333321-1)/31) ≠ 1 :=
      @power_ne_one 14876333321 3 ((14876333321-1)/31) [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 14876333321)^((14876333321-1)/43) ≠ 1 :=
      @power_ne_one 14876333321 3 ((14876333321-1)/43) [false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h279001 : (3 : ZMod 14876333321)^((14876333321-1)/279001) ≠ 1 :=
      @power_ne_one 14876333321 3 ((14876333321-1)/279001) [false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime31,h31,prime43,h43,prime279001,h279001,True.intro⟩

theorem prime17528486383 : Nat.Prime 17528486383 := by
  apply prime_of_checked 17528486383 5 [2,3,3,11,7517,11777] (by decide +kernel)
  · exact @power_one 17528486383 5 (17528486383-1) [false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 17528486383)^((17528486383-1)/2) ≠ 1 :=
      @power_ne_one 17528486383 5 ((17528486383-1)/2) [true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 17528486383)^((17528486383-1)/3) ≠ 1 :=
      @power_ne_one 17528486383 5 ((17528486383-1)/3) [false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 17528486383)^((17528486383-1)/11) ≠ 1 :=
      @power_ne_one 17528486383 5 ((17528486383-1)/11) [false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7517 : (5 : ZMod 17528486383)^((17528486383-1)/7517) ≠ 1 :=
      @power_ne_one 17528486383 5 ((17528486383-1)/7517) [false,true,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11777 : (5 : ZMod 17528486383)^((17528486383-1)/11777) ≠ 1 :=
      @power_ne_one 17528486383 5 ((17528486383-1)/11777) [false,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime7517,h7517,prime11777,h11777,True.intro⟩

theorem prime19683860281 : Nat.Prime 19683860281 := by
  apply prime_of_checked 19683860281 23 [2,2,2,3,5,7,23433167] (by decide +kernel)
  · exact @power_one 19683860281 23 (19683860281-1) [false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 19683860281)^((19683860281-1)/2) ≠ 1 :=
      @power_ne_one 19683860281 23 ((19683860281-1)/2) [false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (23 : ZMod 19683860281)^((19683860281-1)/3) ≠ 1 :=
      @power_ne_one 19683860281 23 ((19683860281-1)/3) [false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 19683860281)^((19683860281-1)/5) ≠ 1 :=
      @power_ne_one 19683860281 23 ((19683860281-1)/5) [false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (23 : ZMod 19683860281)^((19683860281-1)/7) ≠ 1 :=
      @power_ne_one 19683860281 23 ((19683860281-1)/7) [false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23433167 : (23 : ZMod 19683860281)^((19683860281-1)/23433167) ≠ 1 :=
      @power_ne_one 19683860281 23 ((19683860281-1)/23433167) [false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime23433167,h23433167,True.intro⟩

theorem prime20505076001 : Nat.Prime 20505076001 := by
  apply prime_of_checked 20505076001 3 [2,2,2,2,2,5,5,5,5126269] (by decide +kernel)
  · exact @power_one 20505076001 3 (20505076001-1) [false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20505076001)^((20505076001-1)/2) ≠ 1 :=
      @power_ne_one 20505076001 3 ((20505076001-1)/2) [false,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 20505076001)^((20505076001-1)/5) ≠ 1 :=
      @power_ne_one 20505076001 3 ((20505076001-1)/5) [false,false,false,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5126269 : (3 : ZMod 20505076001)^((20505076001-1)/5126269) ≠ 1 :=
      @power_ne_one 20505076001 3 ((20505076001-1)/5126269) [false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime5126269,h5126269,True.intro⟩

theorem prime20505083777 : Nat.Prime 20505083777 := by
  apply prime_of_checked 20505083777 3 [2,2,2,2,2,2,2,8011,19997] (by decide +kernel)
  · exact @power_one 20505083777 3 (20505083777-1) [false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20505083777)^((20505083777-1)/2) ≠ 1 :=
      @power_ne_one 20505083777 3 ((20505083777-1)/2) [false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8011 : (3 : ZMod 20505083777)^((20505083777-1)/8011) ≠ 1 :=
      @power_ne_one 20505083777 3 ((20505083777-1)/8011) [false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19997 : (3 : ZMod 20505083777)^((20505083777-1)/19997) ≠ 1 :=
      @power_ne_one 20505083777 3 ((20505083777-1)/19997) [false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime8011,h8011,prime19997,h19997,True.intro⟩

theorem prime20505083897 : Nat.Prime 20505083897 := by
  apply prime_of_checked 20505083897 3 [2,2,2,11,79,2949523] (by decide +kernel)
  · exact @power_one 20505083897 3 (20505083897-1) [false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20505083897)^((20505083897-1)/2) ≠ 1 :=
      @power_ne_one 20505083897 3 ((20505083897-1)/2) [false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 20505083897)^((20505083897-1)/11) ≠ 1 :=
      @power_ne_one 20505083897 3 ((20505083897-1)/11) [false,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 20505083897)^((20505083897-1)/79) ≠ 1 :=
      @power_ne_one 20505083897 3 ((20505083897-1)/79) [false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2949523 : (3 : ZMod 20505083897)^((20505083897-1)/2949523) ≠ 1 :=
      @power_ne_one 20505083897 3 ((20505083897-1)/2949523) [false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime79,h79,prime2949523,h2949523,True.intro⟩

theorem prime21440114849 : Nat.Prime 21440114849 := by
  apply prime_of_checked 21440114849 3 [2,2,2,2,2,31,21613019] (by decide +kernel)
  · exact @power_one 21440114849 3 (21440114849-1) [false,false,false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 21440114849)^((21440114849-1)/2) ≠ 1 :=
      @power_ne_one 21440114849 3 ((21440114849-1)/2) [false,false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 21440114849)^((21440114849-1)/31) ≠ 1 :=
      @power_ne_one 21440114849 3 ((21440114849-1)/31) [false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21613019 : (3 : ZMod 21440114849)^((21440114849-1)/21613019) ≠ 1 :=
      @power_ne_one 21440114849 3 ((21440114849-1)/21613019) [false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime31,h31,prime21613019,h21613019,True.intro⟩

theorem prime21440732711 : Nat.Prime 21440732711 := by
  apply prime_of_checked 21440732711 19 [2,5,23,2383,39119] (by decide +kernel)
  · exact @power_one 21440732711 19 (21440732711-1) [false,true,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 21440732711)^((21440732711-1)/2) ≠ 1 :=
      @power_ne_one 21440732711 19 ((21440732711-1)/2) [true,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 21440732711)^((21440732711-1)/5) ≠ 1 :=
      @power_ne_one 21440732711 19 ((21440732711-1)/5) [false,true,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (19 : ZMod 21440732711)^((21440732711-1)/23) ≠ 1 :=
      @power_ne_one 21440732711 19 ((21440732711-1)/23) [false,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2383 : (19 : ZMod 21440732711)^((21440732711-1)/2383) ≠ 1 :=
      @power_ne_one 21440732711 19 ((21440732711-1)/2383) [false,true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39119 : (19 : ZMod 21440732711)^((21440732711-1)/39119) ≠ 1 :=
      @power_ne_one 21440732711 19 ((21440732711-1)/39119) [false,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime23,h23,prime2383,h2383,prime39119,h39119,True.intro⟩

theorem prime27566102987 : Nat.Prime 27566102987 := by
  apply prime_of_checked 27566102987 2 [2,83431,165203] (by decide +kernel)
  · exact @power_one 27566102987 2 (27566102987-1) [false,true,false,true,false,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 27566102987)^((27566102987-1)/2) ≠ 1 :=
      @power_ne_one 27566102987 2 ((27566102987-1)/2) [true,false,true,false,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83431 : (2 : ZMod 27566102987)^((27566102987-1)/83431) ≠ 1 :=
      @power_ne_one 27566102987 2 ((27566102987-1)/83431) [false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h165203 : (2 : ZMod 27566102987)^((27566102987-1)/165203) ≠ 1 :=
      @power_ne_one 27566102987 2 ((27566102987-1)/165203) [false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime83431,h83431,prime165203,h165203,True.intro⟩

theorem prime38592289933 : Nat.Prime 38592289933 := by
  apply prime_of_checked 38592289933 5 [2,2,3,7,14891,30853] (by decide +kernel)
  · exact @power_one 38592289933 5 (38592289933-1) [false,false,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 38592289933)^((38592289933-1)/2) ≠ 1 :=
      @power_ne_one 38592289933 5 ((38592289933-1)/2) [false,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 38592289933)^((38592289933-1)/3) ≠ 1 :=
      @power_ne_one 38592289933 5 ((38592289933-1)/3) [false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 38592289933)^((38592289933-1)/7) ≠ 1 :=
      @power_ne_one 38592289933 5 ((38592289933-1)/7) [false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h14891 : (5 : ZMod 38592289933)^((38592289933-1)/14891) ≠ 1 :=
      @power_ne_one 38592289933 5 ((38592289933-1)/14891) [false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h30853 : (5 : ZMod 38592289933)^((38592289933-1)/30853) ≠ 1 :=
      @power_ne_one 38592289933 5 ((38592289933-1)/30853) [false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime14891,h14891,prime30853,h30853,True.intro⟩

theorem prime38594037217 : Nat.Prime 38594037217 := by
  apply prime_of_checked 38594037217 11 [2,2,2,2,2,3,7,47,59,139,149] (by decide +kernel)
  · exact @power_one 38594037217 11 (38594037217-1) [false,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 38594037217)^((38594037217-1)/2) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/2) [false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 38594037217)^((38594037217-1)/3) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/3) [false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 38594037217)^((38594037217-1)/7) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/7) [false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (11 : ZMod 38594037217)^((38594037217-1)/47) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/47) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (11 : ZMod 38594037217)^((38594037217-1)/59) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/59) [false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (11 : ZMod 38594037217)^((38594037217-1)/139) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/139) [false,false,false,false,false,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (11 : ZMod 38594037217)^((38594037217-1)/149) ≠ 1 :=
      @power_ne_one 38594037217 11 ((38594037217-1)/149) [false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime47,h47,prime59,h59,prime139,h139,prime149,h149,True.intro⟩

theorem prime61867352843 : Nat.Prime 61867352843 := by
  apply prime_of_checked 61867352843 2 [2,67,379,1218197] (by decide +kernel)
  · exact @power_one 61867352843 2 (61867352843-1) [false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61867352843)^((61867352843-1)/2) ≠ 1 :=
      @power_ne_one 61867352843 2 ((61867352843-1)/2) [true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 61867352843)^((61867352843-1)/67) ≠ 1 :=
      @power_ne_one 61867352843 2 ((61867352843-1)/67) [false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 61867352843)^((61867352843-1)/379) ≠ 1 :=
      @power_ne_one 61867352843 2 ((61867352843-1)/379) [false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1218197 : (2 : ZMod 61867352843)^((61867352843-1)/1218197) ≠ 1 :=
      @power_ne_one 61867352843 2 ((61867352843-1)/1218197) [false,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime67,h67,prime379,h379,prime1218197,h1218197,True.intro⟩

theorem prime64323256687 : Nat.Prime 64323256687 := by
  apply prime_of_checked 64323256687 3 [2,3,13,29,28436453] (by decide +kernel)
  · exact @power_one 64323256687 3 (64323256687-1) [false,true,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 64323256687)^((64323256687-1)/2) ≠ 1 :=
      @power_ne_one 64323256687 3 ((64323256687-1)/2) [true,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 64323256687)^((64323256687-1)/3) ≠ 1 :=
      @power_ne_one 64323256687 3 ((64323256687-1)/3) [false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 64323256687)^((64323256687-1)/13) ≠ 1 :=
      @power_ne_one 64323256687 3 ((64323256687-1)/13) [false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 64323256687)^((64323256687-1)/29) ≠ 1 :=
      @power_ne_one 64323256687 3 ((64323256687-1)/29) [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h28436453 : (3 : ZMod 64323256687)^((64323256687-1)/28436453) ≠ 1 :=
      @power_ne_one 64323256687 3 ((64323256687-1)/28436453) [false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime29,h29,prime28436453,h28436453,True.intro⟩

theorem prime121241001347 : Nat.Prime 121241001347 := by
  apply prime_of_checked 121241001347 2 [2,19,313,811,12569] (by decide +kernel)
  · exact @power_one 121241001347 2 (121241001347-1) [false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 121241001347)^((121241001347-1)/2) ≠ 1 :=
      @power_ne_one 121241001347 2 ((121241001347-1)/2) [true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 121241001347)^((121241001347-1)/19) ≠ 1 :=
      @power_ne_one 121241001347 2 ((121241001347-1)/19) [false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 121241001347)^((121241001347-1)/313) ≠ 1 :=
      @power_ne_one 121241001347 2 ((121241001347-1)/313) [false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h811 : (2 : ZMod 121241001347)^((121241001347-1)/811) ≠ 1 :=
      @power_ne_one 121241001347 2 ((121241001347-1)/811) [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12569 : (2 : ZMod 121241001347)^((121241001347-1)/12569) ≠ 1 :=
      @power_ne_one 121241001347 2 ((121241001347-1)/12569) [false,true,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime313,h313,prime811,h811,prime12569,h12569,True.intro⟩

theorem prime121508915041 : Nat.Prime 121508915041 := by
  apply prime_of_checked 121508915041 11 [2,2,2,2,2,3,3,5,1249,67559] (by decide +kernel)
  · exact @power_one 121508915041 11 (121508915041-1) [false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 121508915041)^((121508915041-1)/2) ≠ 1 :=
      @power_ne_one 121508915041 11 ((121508915041-1)/2) [false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 121508915041)^((121508915041-1)/3) ≠ 1 :=
      @power_ne_one 121508915041 11 ((121508915041-1)/3) [false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 121508915041)^((121508915041-1)/5) ≠ 1 :=
      @power_ne_one 121508915041 11 ((121508915041-1)/5) [false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1249 : (11 : ZMod 121508915041)^((121508915041-1)/1249) ≠ 1 :=
      @power_ne_one 121508915041 11 ((121508915041-1)/1249) [false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67559 : (11 : ZMod 121508915041)^((121508915041-1)/67559) ≠ 1 :=
      @power_ne_one 121508915041 11 ((121508915041-1)/67559) [false,false,false,false,false,true,false,true,true,false,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime1249,h1249,prime67559,h67559,True.intro⟩

theorem prime121508915057 : Nat.Prime 121508915057 := by
  apply prime_of_checked 121508915057 3 [2,2,2,2,83,91497677] (by decide +kernel)
  · exact @power_one 121508915057 3 (121508915057-1) [false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 121508915057)^((121508915057-1)/2) ≠ 1 :=
      @power_ne_one 121508915057 3 ((121508915057-1)/2) [false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 121508915057)^((121508915057-1)/83) ≠ 1 :=
      @power_ne_one 121508915057 3 ((121508915057-1)/83) [false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h91497677 : (3 : ZMod 121508915057)^((121508915057-1)/91497677) ≠ 1 :=
      @power_ne_one 121508915057 3 ((121508915057-1)/91497677) [false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime83,h83,prime91497677,h91497677,True.intro⟩

theorem prime121508915651 : Nat.Prime 121508915651 := by
  apply prime_of_checked 121508915651 6 [2,5,5,53,45852421] (by decide +kernel)
  · exact @power_one 121508915651 6 (121508915651-1) [false,true,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 121508915651)^((121508915651-1)/2) ≠ 1 :=
      @power_ne_one 121508915651 6 ((121508915651-1)/2) [true,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 121508915651)^((121508915651-1)/5) ≠ 1 :=
      @power_ne_one 121508915651 6 ((121508915651-1)/5) [false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (6 : ZMod 121508915651)^((121508915651-1)/53) ≠ 1 :=
      @power_ne_one 121508915651 6 ((121508915651-1)/53) [false,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45852421 : (6 : ZMod 121508915651)^((121508915651-1)/45852421) ≠ 1 :=
      @power_ne_one 121508915651 6 ((121508915651-1)/45852421) [false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime53,h53,prime45852421,h45852421,True.intro⟩

theorem prime157938954967 : Nat.Prime 157938954967 := by
  apply prime_of_checked 157938954967 6 [2,3,3,13,674952799] (by decide +kernel)
  · exact @power_one 157938954967 6 (157938954967-1) [false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 157938954967)^((157938954967-1)/2) ≠ 1 :=
      @power_ne_one 157938954967 6 ((157938954967-1)/2) [true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 157938954967)^((157938954967-1)/3) ≠ 1 :=
      @power_ne_one 157938954967 6 ((157938954967-1)/3) [false,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 157938954967)^((157938954967-1)/13) ≠ 1 :=
      @power_ne_one 157938954967 6 ((157938954967-1)/13) [false,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h674952799 : (6 : ZMod 157938954967)^((157938954967-1)/674952799) ≠ 1 :=
      @power_ne_one 157938954967 6 ((157938954967-1)/674952799) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime674952799,h674952799,True.intro⟩

theorem prime190155814661 : Nat.Prime 190155814661 := by
  apply prime_of_checked 190155814661 2 [2,2,5,7,113,1879,6397] (by decide +kernel)
  · exact @power_one 190155814661 2 (190155814661-1) [false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 190155814661)^((190155814661-1)/2) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/2) [false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 190155814661)^((190155814661-1)/5) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/5) [false,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 190155814661)^((190155814661-1)/7) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/7) [false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 190155814661)^((190155814661-1)/113) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/113) [false,false,true,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1879 : (2 : ZMod 190155814661)^((190155814661-1)/1879) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/1879) [false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6397 : (2 : ZMod 190155814661)^((190155814661-1)/6397) ≠ 1 :=
      @power_ne_one 190155814661 2 ((190155814661-1)/6397) [false,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime113,h113,prime1879,h1879,prime6397,h6397,True.intro⟩

theorem prime192836161841 : Nat.Prime 192836161841 := by
  apply prime_of_checked 192836161841 3 [2,2,2,2,5,7,107,3218227] (by decide +kernel)
  · exact @power_one 192836161841 3 (192836161841-1) [false,false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 192836161841)^((192836161841-1)/2) ≠ 1 :=
      @power_ne_one 192836161841 3 ((192836161841-1)/2) [false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 192836161841)^((192836161841-1)/5) ≠ 1 :=
      @power_ne_one 192836161841 3 ((192836161841-1)/5) [false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 192836161841)^((192836161841-1)/7) ≠ 1 :=
      @power_ne_one 192836161841 3 ((192836161841-1)/7) [false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 192836161841)^((192836161841-1)/107) ≠ 1 :=
      @power_ne_one 192836161841 3 ((192836161841-1)/107) [false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3218227 : (3 : ZMod 192836161841)^((192836161841-1)/3218227) ≠ 1 :=
      @power_ne_one 192836161841 3 ((192836161841-1)/3218227) [false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime107,h107,prime3218227,h3218227,True.intro⟩

end A154258.ThreePrime621241
