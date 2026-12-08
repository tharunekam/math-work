import Mathlib
import ThreePrime316853C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime3259 : Nat.Prime 3259 := by
  apply prime_of_checked 3259 3 [2,3,3,181] (by decide +kernel)
  · exact @power_one 3259 3 (3259-1) [false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3259)^((3259-1)/2) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/2) [true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3259)^((3259-1)/3) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/3) [false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 3259)^((3259-1)/181) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/181) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime181,h181,True.intro⟩

theorem prime3373 : Nat.Prime 3373 := by
  apply prime_of_checked 3373 5 [2,2,3,281] (by decide +kernel)
  · exact @power_one 3373 5 (3373-1) [false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3373)^((3373-1)/2) ≠ 1 :=
      @power_ne_one 3373 5 ((3373-1)/2) [false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3373)^((3373-1)/3) ≠ 1 :=
      @power_ne_one 3373 5 ((3373-1)/3) [false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (5 : ZMod 3373)^((3373-1)/281) ≠ 1 :=
      @power_ne_one 3373 5 ((3373-1)/281) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime281,h281,True.intro⟩

theorem prime3527 : Nat.Prime 3527 := by
  apply prime_of_checked 3527 5 [2,41,43] (by decide +kernel)
  · exact @power_one 3527 5 (3527-1) [false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3527)^((3527-1)/2) ≠ 1 :=
      @power_ne_one 3527 5 ((3527-1)/2) [true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 3527)^((3527-1)/41) ≠ 1 :=
      @power_ne_one 3527 5 ((3527-1)/41) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 3527)^((3527-1)/43) ≠ 1 :=
      @power_ne_one 3527 5 ((3527-1)/43) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime43,h43,True.intro⟩

theorem prime3571 : Nat.Prime 3571 := by
  apply prime_of_checked 3571 2 [2,3,5,7,17] (by decide +kernel)
  · exact @power_one 3571 2 (3571-1) [false,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3571)^((3571-1)/2) ≠ 1 :=
      @power_ne_one 3571 2 ((3571-1)/2) [true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3571)^((3571-1)/3) ≠ 1 :=
      @power_ne_one 3571 2 ((3571-1)/3) [false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3571)^((3571-1)/5) ≠ 1 :=
      @power_ne_one 3571 2 ((3571-1)/5) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3571)^((3571-1)/7) ≠ 1 :=
      @power_ne_one 3571 2 ((3571-1)/7) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3571)^((3571-1)/17) ≠ 1 :=
      @power_ne_one 3571 2 ((3571-1)/17) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime17,h17,True.intro⟩

theorem prime3583 : Nat.Prime 3583 := by
  apply prime_of_checked 3583 3 [2,3,3,199] (by decide +kernel)
  · exact @power_one 3583 3 (3583-1) [false,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3583)^((3583-1)/2) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/2) [true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3583)^((3583-1)/3) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/3) [false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 3583)^((3583-1)/199) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/199) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime199,h199,True.intro⟩

theorem prime3593 : Nat.Prime 3593 := by
  apply prime_of_checked 3593 3 [2,2,2,449] (by decide +kernel)
  · exact @power_one 3593 3 (3593-1) [false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3593)^((3593-1)/2) ≠ 1 :=
      @power_ne_one 3593 3 ((3593-1)/2) [false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h449 : (3 : ZMod 3593)^((3593-1)/449) ≠ 1 :=
      @power_ne_one 3593 3 ((3593-1)/449) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime449,h449,True.intro⟩

theorem prime3677 : Nat.Prime 3677 := by
  apply prime_of_checked 3677 2 [2,2,919] (by decide +kernel)
  · exact @power_one 3677 2 (3677-1) [false,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3677)^((3677-1)/2) ≠ 1 :=
      @power_ne_one 3677 2 ((3677-1)/2) [false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h919 : (2 : ZMod 3677)^((3677-1)/919) ≠ 1 :=
      @power_ne_one 3677 2 ((3677-1)/919) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime919,h919,True.intro⟩

theorem prime3923 : Nat.Prime 3923 := by
  apply prime_of_checked 3923 2 [2,37,53] (by decide +kernel)
  · exact @power_one 3923 2 (3923-1) [false,true,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3923)^((3923-1)/2) ≠ 1 :=
      @power_ne_one 3923 2 ((3923-1)/2) [true,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 3923)^((3923-1)/37) ≠ 1 :=
      @power_ne_one 3923 2 ((3923-1)/37) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 3923)^((3923-1)/53) ≠ 1 :=
      @power_ne_one 3923 2 ((3923-1)/53) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime37,h37,prime53,h53,True.intro⟩

theorem prime4001 : Nat.Prime 4001 := by
  apply prime_of_checked 4001 3 [2,2,2,2,2,5,5,5] (by decide +kernel)
  · exact @power_one 4001 3 (4001-1) [false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4001)^((4001-1)/2) ≠ 1 :=
      @power_ne_one 4001 3 ((4001-1)/2) [false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 4001)^((4001-1)/5) ≠ 1 :=
      @power_ne_one 4001 3 ((4001-1)/5) [false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

theorem prime4363 : Nat.Prime 4363 := by
  apply prime_of_checked 4363 2 [2,3,727] (by decide +kernel)
  · exact @power_one 4363 2 (4363-1) [false,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4363)^((4363-1)/2) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/2) [true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4363)^((4363-1)/3) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/3) [false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h727 : (2 : ZMod 4363)^((4363-1)/727) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/727) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime727,h727,True.intro⟩

theorem prime4813 : Nat.Prime 4813 := by
  apply prime_of_checked 4813 2 [2,2,3,401] (by decide +kernel)
  · exact @power_one 4813 2 (4813-1) [false,false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4813)^((4813-1)/2) ≠ 1 :=
      @power_ne_one 4813 2 ((4813-1)/2) [false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4813)^((4813-1)/3) ≠ 1 :=
      @power_ne_one 4813 2 ((4813-1)/3) [false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h401 : (2 : ZMod 4813)^((4813-1)/401) ≠ 1 :=
      @power_ne_one 4813 2 ((4813-1)/401) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime401,h401,True.intro⟩

theorem prime4943 : Nat.Prime 4943 := by
  apply prime_of_checked 4943 7 [2,7,353] (by decide +kernel)
  · exact @power_one 4943 7 (4943-1) [false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4943)^((4943-1)/2) ≠ 1 :=
      @power_ne_one 4943 7 ((4943-1)/2) [true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 4943)^((4943-1)/7) ≠ 1 :=
      @power_ne_one 4943 7 ((4943-1)/7) [false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h353 : (7 : ZMod 4943)^((4943-1)/353) ≠ 1 :=
      @power_ne_one 4943 7 ((4943-1)/353) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime353,h353,True.intro⟩

theorem prime5003 : Nat.Prime 5003 := by
  apply prime_of_checked 5003 2 [2,41,61] (by decide +kernel)
  · exact @power_one 5003 2 (5003-1) [false,true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5003)^((5003-1)/2) ≠ 1 :=
      @power_ne_one 5003 2 ((5003-1)/2) [true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 5003)^((5003-1)/41) ≠ 1 :=
      @power_ne_one 5003 2 ((5003-1)/41) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 5003)^((5003-1)/61) ≠ 1 :=
      @power_ne_one 5003 2 ((5003-1)/61) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime61,h61,True.intro⟩

theorem prime5387 : Nat.Prime 5387 := by
  apply prime_of_checked 5387 2 [2,2693] (by decide +kernel)
  · exact @power_one 5387 2 (5387-1) [false,true,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5387)^((5387-1)/2) ≠ 1 :=
      @power_ne_one 5387 2 ((5387-1)/2) [true,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2693 : (2 : ZMod 5387)^((5387-1)/2693) ≠ 1 :=
      @power_ne_one 5387 2 ((5387-1)/2693) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2693,h2693,True.intro⟩

theorem prime5519 : Nat.Prime 5519 := by
  apply prime_of_checked 5519 13 [2,31,89] (by decide +kernel)
  · exact @power_one 5519 13 (5519-1) [false,true,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 5519)^((5519-1)/2) ≠ 1 :=
      @power_ne_one 5519 13 ((5519-1)/2) [true,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (13 : ZMod 5519)^((5519-1)/31) ≠ 1 :=
      @power_ne_one 5519 13 ((5519-1)/31) [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (13 : ZMod 5519)^((5519-1)/89) ≠ 1 :=
      @power_ne_one 5519 13 ((5519-1)/89) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime89,h89,True.intro⟩

theorem prime5743 : Nat.Prime 5743 := by
  apply prime_of_checked 5743 10 [2,3,3,11,29] (by decide +kernel)
  · exact @power_one 5743 10 (5743-1) [false,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5743)^((5743-1)/2) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/2) [true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5743)^((5743-1)/3) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/3) [false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 5743)^((5743-1)/11) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/11) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (10 : ZMod 5743)^((5743-1)/29) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/29) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime29,h29,True.intro⟩

theorem prime5779 : Nat.Prime 5779 := by
  apply prime_of_checked 5779 2 [2,3,3,3,107] (by decide +kernel)
  · exact @power_one 5779 2 (5779-1) [false,true,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5779)^((5779-1)/2) ≠ 1 :=
      @power_ne_one 5779 2 ((5779-1)/2) [true,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5779)^((5779-1)/3) ≠ 1 :=
      @power_ne_one 5779 2 ((5779-1)/3) [false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 5779)^((5779-1)/107) ≠ 1 :=
      @power_ne_one 5779 2 ((5779-1)/107) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime107,h107,True.intro⟩

theorem prime6101 : Nat.Prime 6101 := by
  apply prime_of_checked 6101 2 [2,2,5,5,61] (by decide +kernel)
  · exact @power_one 6101 2 (6101-1) [false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6101)^((6101-1)/2) ≠ 1 :=
      @power_ne_one 6101 2 ((6101-1)/2) [false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 6101)^((6101-1)/5) ≠ 1 :=
      @power_ne_one 6101 2 ((6101-1)/5) [false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 6101)^((6101-1)/61) ≠ 1 :=
      @power_ne_one 6101 2 ((6101-1)/61) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime61,h61,True.intro⟩

theorem prime6217 : Nat.Prime 6217 := by
  apply prime_of_checked 6217 5 [2,2,2,3,7,37] (by decide +kernel)
  · exact @power_one 6217 5 (6217-1) [false,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6217)^((6217-1)/2) ≠ 1 :=
      @power_ne_one 6217 5 ((6217-1)/2) [false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6217)^((6217-1)/3) ≠ 1 :=
      @power_ne_one 6217 5 ((6217-1)/3) [false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 6217)^((6217-1)/7) ≠ 1 :=
      @power_ne_one 6217 5 ((6217-1)/7) [false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 6217)^((6217-1)/37) ≠ 1 :=
      @power_ne_one 6217 5 ((6217-1)/37) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime37,h37,True.intro⟩

theorem prime6287 : Nat.Prime 6287 := by
  apply prime_of_checked 6287 7 [2,7,449] (by decide +kernel)
  · exact @power_one 6287 7 (6287-1) [false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 6287)^((6287-1)/2) ≠ 1 :=
      @power_ne_one 6287 7 ((6287-1)/2) [true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 6287)^((6287-1)/7) ≠ 1 :=
      @power_ne_one 6287 7 ((6287-1)/7) [false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h449 : (7 : ZMod 6287)^((6287-1)/449) ≠ 1 :=
      @power_ne_one 6287 7 ((6287-1)/449) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime449,h449,True.intro⟩

theorem prime6329 : Nat.Prime 6329 := by
  apply prime_of_checked 6329 3 [2,2,2,7,113] (by decide +kernel)
  · exact @power_one 6329 3 (6329-1) [false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6329)^((6329-1)/2) ≠ 1 :=
      @power_ne_one 6329 3 ((6329-1)/2) [false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 6329)^((6329-1)/7) ≠ 1 :=
      @power_ne_one 6329 3 ((6329-1)/7) [false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (3 : ZMod 6329)^((6329-1)/113) ≠ 1 :=
      @power_ne_one 6329 3 ((6329-1)/113) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime113,h113,True.intro⟩

theorem prime6653 : Nat.Prime 6653 := by
  apply prime_of_checked 6653 2 [2,2,1663] (by decide +kernel)
  · exact @power_one 6653 2 (6653-1) [false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6653)^((6653-1)/2) ≠ 1 :=
      @power_ne_one 6653 2 ((6653-1)/2) [false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1663 : (2 : ZMod 6653)^((6653-1)/1663) ≠ 1 :=
      @power_ne_one 6653 2 ((6653-1)/1663) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1663,h1663,True.intro⟩

theorem prime6883 : Nat.Prime 6883 := by
  apply prime_of_checked 6883 2 [2,3,31,37] (by decide +kernel)
  · exact @power_one 6883 2 (6883-1) [false,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6883)^((6883-1)/2) ≠ 1 :=
      @power_ne_one 6883 2 ((6883-1)/2) [true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6883)^((6883-1)/3) ≠ 1 :=
      @power_ne_one 6883 2 ((6883-1)/3) [false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 6883)^((6883-1)/31) ≠ 1 :=
      @power_ne_one 6883 2 ((6883-1)/31) [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 6883)^((6883-1)/37) ≠ 1 :=
      @power_ne_one 6883 2 ((6883-1)/37) [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime31,h31,prime37,h37,True.intro⟩

theorem prime7057 : Nat.Prime 7057 := by
  apply prime_of_checked 7057 5 [2,2,2,2,3,3,7,7] (by decide +kernel)
  · exact @power_one 7057 5 (7057-1) [false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7057)^((7057-1)/2) ≠ 1 :=
      @power_ne_one 7057 5 ((7057-1)/2) [false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7057)^((7057-1)/3) ≠ 1 :=
      @power_ne_one 7057 5 ((7057-1)/3) [false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 7057)^((7057-1)/7) ≠ 1 :=
      @power_ne_one 7057 5 ((7057-1)/7) [false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,True.intro⟩

theorem prime7159 : Nat.Prime 7159 := by
  apply prime_of_checked 7159 3 [2,3,1193] (by decide +kernel)
  · exact @power_one 7159 3 (7159-1) [false,true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7159)^((7159-1)/2) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/2) [true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 7159)^((7159-1)/3) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/3) [false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1193 : (3 : ZMod 7159)^((7159-1)/1193) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/1193) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1193,h1193,True.intro⟩

theorem prime7333 : Nat.Prime 7333 := by
  apply prime_of_checked 7333 6 [2,2,3,13,47] (by decide +kernel)
  · exact @power_one 7333 6 (7333-1) [false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 7333)^((7333-1)/2) ≠ 1 :=
      @power_ne_one 7333 6 ((7333-1)/2) [false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 7333)^((7333-1)/3) ≠ 1 :=
      @power_ne_one 7333 6 ((7333-1)/3) [false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 7333)^((7333-1)/13) ≠ 1 :=
      @power_ne_one 7333 6 ((7333-1)/13) [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (6 : ZMod 7333)^((7333-1)/47) ≠ 1 :=
      @power_ne_one 7333 6 ((7333-1)/47) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime47,h47,True.intro⟩

theorem prime7459 : Nat.Prime 7459 := by
  apply prime_of_checked 7459 2 [2,3,11,113] (by decide +kernel)
  · exact @power_one 7459 2 (7459-1) [false,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7459)^((7459-1)/2) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/2) [true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7459)^((7459-1)/3) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/3) [false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 7459)^((7459-1)/11) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/11) [false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 7459)^((7459-1)/113) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/113) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime113,h113,True.intro⟩

theorem prime7793 : Nat.Prime 7793 := by
  apply prime_of_checked 7793 3 [2,2,2,2,487] (by decide +kernel)
  · exact @power_one 7793 3 (7793-1) [false,false,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7793)^((7793-1)/2) ≠ 1 :=
      @power_ne_one 7793 3 ((7793-1)/2) [false,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h487 : (3 : ZMod 7793)^((7793-1)/487) ≠ 1 :=
      @power_ne_one 7793 3 ((7793-1)/487) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime487,h487,True.intro⟩

theorem prime8171 : Nat.Prime 8171 := by
  apply prime_of_checked 8171 2 [2,5,19,43] (by decide +kernel)
  · exact @power_one 8171 2 (8171-1) [false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8171)^((8171-1)/2) ≠ 1 :=
      @power_ne_one 8171 2 ((8171-1)/2) [true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 8171)^((8171-1)/5) ≠ 1 :=
      @power_ne_one 8171 2 ((8171-1)/5) [false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 8171)^((8171-1)/19) ≠ 1 :=
      @power_ne_one 8171 2 ((8171-1)/19) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 8171)^((8171-1)/43) ≠ 1 :=
      @power_ne_one 8171 2 ((8171-1)/43) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime19,h19,prime43,h43,True.intro⟩

theorem prime8221 : Nat.Prime 8221 := by
  apply prime_of_checked 8221 2 [2,2,3,5,137] (by decide +kernel)
  · exact @power_one 8221 2 (8221-1) [false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8221)^((8221-1)/2) ≠ 1 :=
      @power_ne_one 8221 2 ((8221-1)/2) [false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8221)^((8221-1)/3) ≠ 1 :=
      @power_ne_one 8221 2 ((8221-1)/3) [false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 8221)^((8221-1)/5) ≠ 1 :=
      @power_ne_one 8221 2 ((8221-1)/5) [false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 8221)^((8221-1)/137) ≠ 1 :=
      @power_ne_one 8221 2 ((8221-1)/137) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime137,h137,True.intro⟩

theorem prime9209 : Nat.Prime 9209 := by
  apply prime_of_checked 9209 3 [2,2,2,1151] (by decide +kernel)
  · exact @power_one 9209 3 (9209-1) [false,false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9209)^((9209-1)/2) ≠ 1 :=
      @power_ne_one 9209 3 ((9209-1)/2) [false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1151 : (3 : ZMod 9209)^((9209-1)/1151) ≠ 1 :=
      @power_ne_one 9209 3 ((9209-1)/1151) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime1151,h1151,True.intro⟩

theorem prime10337 : Nat.Prime 10337 := by
  apply prime_of_checked 10337 3 [2,2,2,2,2,17,19] (by decide +kernel)
  · exact @power_one 10337 3 (10337-1) [false,false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10337)^((10337-1)/2) ≠ 1 :=
      @power_ne_one 10337 3 ((10337-1)/2) [false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 10337)^((10337-1)/17) ≠ 1 :=
      @power_ne_one 10337 3 ((10337-1)/17) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 10337)^((10337-1)/19) ≠ 1 :=
      @power_ne_one 10337 3 ((10337-1)/19) [false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime19,h19,True.intro⟩

theorem prime12239 : Nat.Prime 12239 := by
  apply prime_of_checked 12239 13 [2,29,211] (by decide +kernel)
  · exact @power_one 12239 13 (12239-1) [false,true,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 12239)^((12239-1)/2) ≠ 1 :=
      @power_ne_one 12239 13 ((12239-1)/2) [true,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (13 : ZMod 12239)^((12239-1)/29) ≠ 1 :=
      @power_ne_one 12239 13 ((12239-1)/29) [false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h211 : (13 : ZMod 12239)^((12239-1)/211) ≠ 1 :=
      @power_ne_one 12239 13 ((12239-1)/211) [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime211,h211,True.intro⟩

theorem prime12379 : Nat.Prime 12379 := by
  apply prime_of_checked 12379 2 [2,3,2063] (by decide +kernel)
  · exact @power_one 12379 2 (12379-1) [false,true,false,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12379)^((12379-1)/2) ≠ 1 :=
      @power_ne_one 12379 2 ((12379-1)/2) [true,false,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12379)^((12379-1)/3) ≠ 1 :=
      @power_ne_one 12379 2 ((12379-1)/3) [false,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2063 : (2 : ZMod 12379)^((12379-1)/2063) ≠ 1 :=
      @power_ne_one 12379 2 ((12379-1)/2063) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime2063,h2063,True.intro⟩

theorem prime12659 : Nat.Prime 12659 := by
  apply prime_of_checked 12659 2 [2,6329] (by decide +kernel)
  · exact @power_one 12659 2 (12659-1) [false,true,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12659)^((12659-1)/2) ≠ 1 :=
      @power_ne_one 12659 2 ((12659-1)/2) [true,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6329 : (2 : ZMod 12659)^((12659-1)/6329) ≠ 1 :=
      @power_ne_one 12659 2 ((12659-1)/6329) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime6329,h6329,True.intro⟩

theorem prime12829 : Nat.Prime 12829 := by
  apply prime_of_checked 12829 2 [2,2,3,1069] (by decide +kernel)
  · exact @power_one 12829 2 (12829-1) [false,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12829)^((12829-1)/2) ≠ 1 :=
      @power_ne_one 12829 2 ((12829-1)/2) [false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12829)^((12829-1)/3) ≠ 1 :=
      @power_ne_one 12829 2 ((12829-1)/3) [false,false,true,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1069 : (2 : ZMod 12829)^((12829-1)/1069) ≠ 1 :=
      @power_ne_one 12829 2 ((12829-1)/1069) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1069,h1069,True.intro⟩

theorem prime12841 : Nat.Prime 12841 := by
  apply prime_of_checked 12841 21 [2,2,2,3,5,107] (by decide +kernel)
  · exact @power_one 12841 21 (12841-1) [false,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (21 : ZMod 12841)^((12841-1)/2) ≠ 1 :=
      @power_ne_one 12841 21 ((12841-1)/2) [false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 12841)^((12841-1)/3) ≠ 1 :=
      @power_ne_one 12841 21 ((12841-1)/3) [false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (21 : ZMod 12841)^((12841-1)/5) ≠ 1 :=
      @power_ne_one 12841 21 ((12841-1)/5) [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (21 : ZMod 12841)^((12841-1)/107) ≠ 1 :=
      @power_ne_one 12841 21 ((12841-1)/107) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime107,h107,True.intro⟩

theorem prime12953 : Nat.Prime 12953 := by
  apply prime_of_checked 12953 3 [2,2,2,1619] (by decide +kernel)
  · exact @power_one 12953 3 (12953-1) [false,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12953)^((12953-1)/2) ≠ 1 :=
      @power_ne_one 12953 3 ((12953-1)/2) [false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1619 : (3 : ZMod 12953)^((12953-1)/1619) ≠ 1 :=
      @power_ne_one 12953 3 ((12953-1)/1619) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime1619,h1619,True.intro⟩

theorem prime14011 : Nat.Prime 14011 := by
  apply prime_of_checked 14011 2 [2,3,5,467] (by decide +kernel)
  · exact @power_one 14011 2 (14011-1) [false,true,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14011)^((14011-1)/2) ≠ 1 :=
      @power_ne_one 14011 2 ((14011-1)/2) [true,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14011)^((14011-1)/3) ≠ 1 :=
      @power_ne_one 14011 2 ((14011-1)/3) [false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 14011)^((14011-1)/5) ≠ 1 :=
      @power_ne_one 14011 2 ((14011-1)/5) [false,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h467 : (2 : ZMod 14011)^((14011-1)/467) ≠ 1 :=
      @power_ne_one 14011 2 ((14011-1)/467) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime467,h467,True.intro⟩

theorem prime14347 : Nat.Prime 14347 := by
  apply prime_of_checked 14347 3 [2,3,3,797] (by decide +kernel)
  · exact @power_one 14347 3 (14347-1) [false,true,false,true,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 14347)^((14347-1)/2) ≠ 1 :=
      @power_ne_one 14347 3 ((14347-1)/2) [true,false,true,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 14347)^((14347-1)/3) ≠ 1 :=
      @power_ne_one 14347 3 ((14347-1)/3) [false,true,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h797 : (3 : ZMod 14347)^((14347-1)/797) ≠ 1 :=
      @power_ne_one 14347 3 ((14347-1)/797) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime797,h797,True.intro⟩

end A154258.ThreePrime316853
