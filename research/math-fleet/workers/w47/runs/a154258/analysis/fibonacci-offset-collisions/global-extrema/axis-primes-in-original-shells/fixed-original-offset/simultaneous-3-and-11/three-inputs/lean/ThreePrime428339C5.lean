import Mathlib
import ThreePrime428339C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime11959 : Nat.Prime 11959 := by
  apply prime_of_checked 11959 3 [2,3,1993] (by decide +kernel)
  · exact @power_one 11959 3 (11959-1) [false,true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11959)^((11959-1)/2) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/2) [true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11959)^((11959-1)/3) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/3) [false,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1993 : (3 : ZMod 11959)^((11959-1)/1993) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/1993) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1993,h1993,True.intro⟩

theorem prime12097 : Nat.Prime 12097 := by
  apply prime_of_checked 12097 5 [2,2,2,2,2,2,3,3,3,7] (by decide +kernel)
  · exact @power_one 12097 5 (12097-1) [false,false,false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 12097)^((12097-1)/2) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/2) [false,false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 12097)^((12097-1)/3) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/3) [false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 12097)^((12097-1)/7) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/7) [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

theorem prime12211 : Nat.Prime 12211 := by
  apply prime_of_checked 12211 2 [2,3,5,11,37] (by decide +kernel)
  · exact @power_one 12211 2 (12211-1) [false,true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12211)^((12211-1)/2) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/2) [true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12211)^((12211-1)/3) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/3) [false,true,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12211)^((12211-1)/5) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/5) [false,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 12211)^((12211-1)/11) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/11) [false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 12211)^((12211-1)/37) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/37) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime37,h37,True.intro⟩

theorem prime12253 : Nat.Prime 12253 := by
  apply prime_of_checked 12253 2 [2,2,3,1021] (by decide +kernel)
  · exact @power_one 12253 2 (12253-1) [false,false,true,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12253)^((12253-1)/2) ≠ 1 :=
      @power_ne_one 12253 2 ((12253-1)/2) [false,true,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12253)^((12253-1)/3) ≠ 1 :=
      @power_ne_one 12253 2 ((12253-1)/3) [false,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1021 : (2 : ZMod 12253)^((12253-1)/1021) ≠ 1 :=
      @power_ne_one 12253 2 ((12253-1)/1021) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1021,h1021,True.intro⟩

theorem prime12413 : Nat.Prime 12413 := by
  apply prime_of_checked 12413 2 [2,2,29,107] (by decide +kernel)
  · exact @power_one 12413 2 (12413-1) [false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12413)^((12413-1)/2) ≠ 1 :=
      @power_ne_one 12413 2 ((12413-1)/2) [false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 12413)^((12413-1)/29) ≠ 1 :=
      @power_ne_one 12413 2 ((12413-1)/29) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 12413)^((12413-1)/107) ≠ 1 :=
      @power_ne_one 12413 2 ((12413-1)/107) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime29,h29,prime107,h107,True.intro⟩

theorem prime13043 : Nat.Prime 13043 := by
  apply prime_of_checked 13043 2 [2,6521] (by decide +kernel)
  · exact @power_one 13043 2 (13043-1) [false,true,false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13043)^((13043-1)/2) ≠ 1 :=
      @power_ne_one 13043 2 ((13043-1)/2) [true,false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6521 : (2 : ZMod 13043)^((13043-1)/6521) ≠ 1 :=
      @power_ne_one 13043 2 ((13043-1)/6521) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime6521,h6521,True.intro⟩

theorem prime13249 : Nat.Prime 13249 := by
  apply prime_of_checked 13249 7 [2,2,2,2,2,2,3,3,23] (by decide +kernel)
  · exact @power_one 13249 7 (13249-1) [false,false,false,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 13249)^((13249-1)/2) ≠ 1 :=
      @power_ne_one 13249 7 ((13249-1)/2) [false,false,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 13249)^((13249-1)/3) ≠ 1 :=
      @power_ne_one 13249 7 ((13249-1)/3) [false,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 13249)^((13249-1)/23) ≠ 1 :=
      @power_ne_one 13249 7 ((13249-1)/23) [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime23,h23,True.intro⟩

theorem prime14489 : Nat.Prime 14489 := by
  apply prime_of_checked 14489 3 [2,2,2,1811] (by decide +kernel)
  · exact @power_one 14489 3 (14489-1) [false,false,false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 14489)^((14489-1)/2) ≠ 1 :=
      @power_ne_one 14489 3 ((14489-1)/2) [false,false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1811 : (3 : ZMod 14489)^((14489-1)/1811) ≠ 1 :=
      @power_ne_one 14489 3 ((14489-1)/1811) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime1811,h1811,True.intro⟩

theorem prime14939 : Nat.Prime 14939 := by
  apply prime_of_checked 14939 2 [2,7,11,97] (by decide +kernel)
  · exact @power_one 14939 2 (14939-1) [false,true,false,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14939)^((14939-1)/2) ≠ 1 :=
      @power_ne_one 14939 2 ((14939-1)/2) [true,false,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 14939)^((14939-1)/7) ≠ 1 :=
      @power_ne_one 14939 2 ((14939-1)/7) [false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 14939)^((14939-1)/11) ≠ 1 :=
      @power_ne_one 14939 2 ((14939-1)/11) [false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 14939)^((14939-1)/97) ≠ 1 :=
      @power_ne_one 14939 2 ((14939-1)/97) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11,h11,prime97,h97,True.intro⟩

theorem prime15161 : Nat.Prime 15161 := by
  apply prime_of_checked 15161 3 [2,2,2,5,379] (by decide +kernel)
  · exact @power_one 15161 3 (15161-1) [false,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 15161)^((15161-1)/2) ≠ 1 :=
      @power_ne_one 15161 3 ((15161-1)/2) [false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 15161)^((15161-1)/5) ≠ 1 :=
      @power_ne_one 15161 3 ((15161-1)/5) [false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (3 : ZMod 15161)^((15161-1)/379) ≠ 1 :=
      @power_ne_one 15161 3 ((15161-1)/379) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime379,h379,True.intro⟩

theorem prime15263 : Nat.Prime 15263 := by
  apply prime_of_checked 15263 5 [2,13,587] (by decide +kernel)
  · exact @power_one 15263 5 (15263-1) [false,true,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15263)^((15263-1)/2) ≠ 1 :=
      @power_ne_one 15263 5 ((15263-1)/2) [true,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 15263)^((15263-1)/13) ≠ 1 :=
      @power_ne_one 15263 5 ((15263-1)/13) [false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (5 : ZMod 15263)^((15263-1)/587) ≠ 1 :=
      @power_ne_one 15263 5 ((15263-1)/587) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime587,h587,True.intro⟩

theorem prime15739 : Nat.Prime 15739 := by
  apply prime_of_checked 15739 2 [2,3,43,61] (by decide +kernel)
  · exact @power_one 15739 2 (15739-1) [false,true,false,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15739)^((15739-1)/2) ≠ 1 :=
      @power_ne_one 15739 2 ((15739-1)/2) [true,false,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15739)^((15739-1)/3) ≠ 1 :=
      @power_ne_one 15739 2 ((15739-1)/3) [false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 15739)^((15739-1)/43) ≠ 1 :=
      @power_ne_one 15739 2 ((15739-1)/43) [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 15739)^((15739-1)/61) ≠ 1 :=
      @power_ne_one 15739 2 ((15739-1)/61) [false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime43,h43,prime61,h61,True.intro⟩

theorem prime16417 : Nat.Prime 16417 := by
  apply prime_of_checked 16417 10 [2,2,2,2,2,3,3,3,19] (by decide +kernel)
  · exact @power_one 16417 10 (16417-1) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 16417)^((16417-1)/2) ≠ 1 :=
      @power_ne_one 16417 10 ((16417-1)/2) [false,false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 16417)^((16417-1)/3) ≠ 1 :=
      @power_ne_one 16417 10 ((16417-1)/3) [false,false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 16417)^((16417-1)/19) ≠ 1 :=
      @power_ne_one 16417 10 ((16417-1)/19) [false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime19,h19,True.intro⟩

theorem prime17471 : Nat.Prime 17471 := by
  apply prime_of_checked 17471 11 [2,5,1747] (by decide +kernel)
  · exact @power_one 17471 11 (17471-1) [false,true,true,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 17471)^((17471-1)/2) ≠ 1 :=
      @power_ne_one 17471 11 ((17471-1)/2) [true,true,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 17471)^((17471-1)/5) ≠ 1 :=
      @power_ne_one 17471 11 ((17471-1)/5) [false,true,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1747 : (11 : ZMod 17471)^((17471-1)/1747) ≠ 1 :=
      @power_ne_one 17471 11 ((17471-1)/1747) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1747,h1747,True.intro⟩

theorem prime18301 : Nat.Prime 18301 := by
  apply prime_of_checked 18301 6 [2,2,3,5,5,61] (by decide +kernel)
  · exact @power_one 18301 6 (18301-1) [false,false,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 18301)^((18301-1)/2) ≠ 1 :=
      @power_ne_one 18301 6 ((18301-1)/2) [false,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 18301)^((18301-1)/3) ≠ 1 :=
      @power_ne_one 18301 6 ((18301-1)/3) [false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 18301)^((18301-1)/5) ≠ 1 :=
      @power_ne_one 18301 6 ((18301-1)/5) [false,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 18301)^((18301-1)/61) ≠ 1 :=
      @power_ne_one 18301 6 ((18301-1)/61) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime61,h61,True.intro⟩

theorem prime18637 : Nat.Prime 18637 := by
  apply prime_of_checked 18637 2 [2,2,3,1553] (by decide +kernel)
  · exact @power_one 18637 2 (18637-1) [false,false,true,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 18637)^((18637-1)/2) ≠ 1 :=
      @power_ne_one 18637 2 ((18637-1)/2) [false,true,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 18637)^((18637-1)/3) ≠ 1 :=
      @power_ne_one 18637 2 ((18637-1)/3) [false,false,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1553 : (2 : ZMod 18637)^((18637-1)/1553) ≠ 1 :=
      @power_ne_one 18637 2 ((18637-1)/1553) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1553,h1553,True.intro⟩

theorem prime19421 : Nat.Prime 19421 := by
  apply prime_of_checked 19421 3 [2,2,5,971] (by decide +kernel)
  · exact @power_one 19421 3 (19421-1) [false,false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 19421)^((19421-1)/2) ≠ 1 :=
      @power_ne_one 19421 3 ((19421-1)/2) [false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 19421)^((19421-1)/5) ≠ 1 :=
      @power_ne_one 19421 3 ((19421-1)/5) [false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h971 : (3 : ZMod 19421)^((19421-1)/971) ≠ 1 :=
      @power_ne_one 19421 3 ((19421-1)/971) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime971,h971,True.intro⟩

theorem prime20183 : Nat.Prime 20183 := by
  apply prime_of_checked 20183 5 [2,10091] (by decide +kernel)
  · exact @power_one 20183 5 (20183-1) [false,true,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 20183)^((20183-1)/2) ≠ 1 :=
      @power_ne_one 20183 5 ((20183-1)/2) [true,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10091 : (5 : ZMod 20183)^((20183-1)/10091) ≠ 1 :=
      @power_ne_one 20183 5 ((20183-1)/10091) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime10091,h10091,True.intro⟩

theorem prime20249 : Nat.Prime 20249 := by
  apply prime_of_checked 20249 3 [2,2,2,2531] (by decide +kernel)
  · exact @power_one 20249 3 (20249-1) [false,false,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20249)^((20249-1)/2) ≠ 1 :=
      @power_ne_one 20249 3 ((20249-1)/2) [false,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2531 : (3 : ZMod 20249)^((20249-1)/2531) ≠ 1 :=
      @power_ne_one 20249 3 ((20249-1)/2531) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2531,h2531,True.intro⟩

theorem prime21419 : Nat.Prime 21419 := by
  apply prime_of_checked 21419 2 [2,10709] (by decide +kernel)
  · exact @power_one 21419 2 (21419-1) [false,true,false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21419)^((21419-1)/2) ≠ 1 :=
      @power_ne_one 21419 2 ((21419-1)/2) [true,false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10709 : (2 : ZMod 21419)^((21419-1)/10709) ≠ 1 :=
      @power_ne_one 21419 2 ((21419-1)/10709) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime10709,h10709,True.intro⟩

theorem prime21799 : Nat.Prime 21799 := by
  apply prime_of_checked 21799 7 [2,3,3,7,173] (by decide +kernel)
  · exact @power_one 21799 7 (21799-1) [false,true,true,false,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 21799)^((21799-1)/2) ≠ 1 :=
      @power_ne_one 21799 7 ((21799-1)/2) [true,true,false,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 21799)^((21799-1)/3) ≠ 1 :=
      @power_ne_one 21799 7 ((21799-1)/3) [false,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 21799)^((21799-1)/7) ≠ 1 :=
      @power_ne_one 21799 7 ((21799-1)/7) [false,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (7 : ZMod 21799)^((21799-1)/173) ≠ 1 :=
      @power_ne_one 21799 7 ((21799-1)/173) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime173,h173,True.intro⟩

theorem prime22643 : Nat.Prime 22643 := by
  apply prime_of_checked 22643 2 [2,11321] (by decide +kernel)
  · exact @power_one 22643 2 (22643-1) [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22643)^((22643-1)/2) ≠ 1 :=
      @power_ne_one 22643 2 ((22643-1)/2) [true,false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11321 : (2 : ZMod 22643)^((22643-1)/11321) ≠ 1 :=
      @power_ne_one 22643 2 ((22643-1)/11321) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11321,h11321,True.intro⟩

theorem prime23687 : Nat.Prime 23687 := by
  apply prime_of_checked 23687 5 [2,13,911] (by decide +kernel)
  · exact @power_one 23687 5 (23687-1) [false,true,true,false,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 23687)^((23687-1)/2) ≠ 1 :=
      @power_ne_one 23687 5 ((23687-1)/2) [true,true,false,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 23687)^((23687-1)/13) ≠ 1 :=
      @power_ne_one 23687 5 ((23687-1)/13) [false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h911 : (5 : ZMod 23687)^((23687-1)/911) ≠ 1 :=
      @power_ne_one 23687 5 ((23687-1)/911) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime911,h911,True.intro⟩

theorem prime23909 : Nat.Prime 23909 := by
  apply prime_of_checked 23909 2 [2,2,43,139] (by decide +kernel)
  · exact @power_one 23909 2 (23909-1) [false,false,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23909)^((23909-1)/2) ≠ 1 :=
      @power_ne_one 23909 2 ((23909-1)/2) [false,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 23909)^((23909-1)/43) ≠ 1 :=
      @power_ne_one 23909 2 ((23909-1)/43) [false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 23909)^((23909-1)/139) ≠ 1 :=
      @power_ne_one 23909 2 ((23909-1)/139) [false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime43,h43,prime139,h139,True.intro⟩

theorem prime24317 : Nat.Prime 24317 := by
  apply prime_of_checked 24317 2 [2,2,6079] (by decide +kernel)
  · exact @power_one 24317 2 (24317-1) [false,false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24317)^((24317-1)/2) ≠ 1 :=
      @power_ne_one 24317 2 ((24317-1)/2) [false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6079 : (2 : ZMod 24317)^((24317-1)/6079) ≠ 1 :=
      @power_ne_one 24317 2 ((24317-1)/6079) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime6079,h6079,True.intro⟩

theorem prime27361 : Nat.Prime 27361 := by
  apply prime_of_checked 27361 7 [2,2,2,2,2,3,3,5,19] (by decide +kernel)
  · exact @power_one 27361 7 (27361-1) [false,false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 27361)^((27361-1)/2) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/2) [false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 27361)^((27361-1)/3) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/3) [false,false,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 27361)^((27361-1)/5) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/5) [false,false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 27361)^((27361-1)/19) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/19) [false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,True.intro⟩

theorem prime27617 : Nat.Prime 27617 := by
  apply prime_of_checked 27617 3 [2,2,2,2,2,863] (by decide +kernel)
  · exact @power_one 27617 3 (27617-1) [false,false,false,false,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 27617)^((27617-1)/2) ≠ 1 :=
      @power_ne_one 27617 3 ((27617-1)/2) [false,false,false,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h863 : (3 : ZMod 27617)^((27617-1)/863) ≠ 1 :=
      @power_ne_one 27617 3 ((27617-1)/863) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime863,h863,True.intro⟩

theorem prime27773 : Nat.Prime 27773 := by
  apply prime_of_checked 27773 2 [2,2,53,131] (by decide +kernel)
  · exact @power_one 27773 2 (27773-1) [false,false,true,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 27773)^((27773-1)/2) ≠ 1 :=
      @power_ne_one 27773 2 ((27773-1)/2) [false,true,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 27773)^((27773-1)/53) ≠ 1 :=
      @power_ne_one 27773 2 ((27773-1)/53) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 27773)^((27773-1)/131) ≠ 1 :=
      @power_ne_one 27773 2 ((27773-1)/131) [false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime53,h53,prime131,h131,True.intro⟩

theorem prime28057 : Nat.Prime 28057 := by
  apply prime_of_checked 28057 5 [2,2,2,3,7,167] (by decide +kernel)
  · exact @power_one 28057 5 (28057-1) [false,false,false,true,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 28057)^((28057-1)/2) ≠ 1 :=
      @power_ne_one 28057 5 ((28057-1)/2) [false,false,true,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 28057)^((28057-1)/3) ≠ 1 :=
      @power_ne_one 28057 5 ((28057-1)/3) [false,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 28057)^((28057-1)/7) ≠ 1 :=
      @power_ne_one 28057 5 ((28057-1)/7) [false,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (5 : ZMod 28057)^((28057-1)/167) ≠ 1 :=
      @power_ne_one 28057 5 ((28057-1)/167) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime167,h167,True.intro⟩

theorem prime28541 : Nat.Prime 28541 := by
  apply prime_of_checked 28541 2 [2,2,5,1427] (by decide +kernel)
  · exact @power_one 28541 2 (28541-1) [false,false,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 28541)^((28541-1)/2) ≠ 1 :=
      @power_ne_one 28541 2 ((28541-1)/2) [false,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 28541)^((28541-1)/5) ≠ 1 :=
      @power_ne_one 28541 2 ((28541-1)/5) [false,false,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1427 : (2 : ZMod 28541)^((28541-1)/1427) ≠ 1 :=
      @power_ne_one 28541 2 ((28541-1)/1427) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime1427,h1427,True.intro⟩

theorem prime28979 : Nat.Prime 28979 := by
  apply prime_of_checked 28979 2 [2,14489] (by decide +kernel)
  · exact @power_one 28979 2 (28979-1) [false,true,false,false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 28979)^((28979-1)/2) ≠ 1 :=
      @power_ne_one 28979 2 ((28979-1)/2) [true,false,false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14489 : (2 : ZMod 28979)^((28979-1)/14489) ≠ 1 :=
      @power_ne_one 28979 2 ((28979-1)/14489) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime14489,h14489,True.intro⟩

theorem prime29063 : Nat.Prime 29063 := by
  apply prime_of_checked 29063 10 [2,11,1321] (by decide +kernel)
  · exact @power_one 29063 10 (29063-1) [false,true,true,false,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 29063)^((29063-1)/2) ≠ 1 :=
      @power_ne_one 29063 10 ((29063-1)/2) [true,true,false,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 29063)^((29063-1)/11) ≠ 1 :=
      @power_ne_one 29063 10 ((29063-1)/11) [false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1321 : (10 : ZMod 29063)^((29063-1)/1321) ≠ 1 :=
      @power_ne_one 29063 10 ((29063-1)/1321) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime1321,h1321,True.intro⟩

theorem prime29671 : Nat.Prime 29671 := by
  apply prime_of_checked 29671 6 [2,3,5,23,43] (by decide +kernel)
  · exact @power_one 29671 6 (29671-1) [false,true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 29671)^((29671-1)/2) ≠ 1 :=
      @power_ne_one 29671 6 ((29671-1)/2) [true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 29671)^((29671-1)/3) ≠ 1 :=
      @power_ne_one 29671 6 ((29671-1)/3) [false,true,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 29671)^((29671-1)/5) ≠ 1 :=
      @power_ne_one 29671 6 ((29671-1)/5) [false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 29671)^((29671-1)/23) ≠ 1 :=
      @power_ne_one 29671 6 ((29671-1)/23) [false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 29671)^((29671-1)/43) ≠ 1 :=
      @power_ne_one 29671 6 ((29671-1)/43) [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime23,h23,prime43,h43,True.intro⟩

theorem prime29837 : Nat.Prime 29837 := by
  apply prime_of_checked 29837 2 [2,2,7459] (by decide +kernel)
  · exact @power_one 29837 2 (29837-1) [false,false,true,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 29837)^((29837-1)/2) ≠ 1 :=
      @power_ne_one 29837 2 ((29837-1)/2) [false,true,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7459 : (2 : ZMod 29837)^((29837-1)/7459) ≠ 1 :=
      @power_ne_one 29837 2 ((29837-1)/7459) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7459,h7459,True.intro⟩

theorem prime30323 : Nat.Prime 30323 := by
  apply prime_of_checked 30323 2 [2,15161] (by decide +kernel)
  · exact @power_one 30323 2 (30323-1) [false,true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30323)^((30323-1)/2) ≠ 1 :=
      @power_ne_one 30323 2 ((30323-1)/2) [true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15161 : (2 : ZMod 30323)^((30323-1)/15161) ≠ 1 :=
      @power_ne_one 30323 2 ((30323-1)/15161) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime15161,h15161,True.intro⟩

theorem prime31177 : Nat.Prime 31177 := by
  apply prime_of_checked 31177 7 [2,2,2,3,3,433] (by decide +kernel)
  · exact @power_one 31177 7 (31177-1) [false,false,false,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 31177)^((31177-1)/2) ≠ 1 :=
      @power_ne_one 31177 7 ((31177-1)/2) [false,false,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 31177)^((31177-1)/3) ≠ 1 :=
      @power_ne_one 31177 7 ((31177-1)/3) [false,false,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h433 : (7 : ZMod 31177)^((31177-1)/433) ≠ 1 :=
      @power_ne_one 31177 7 ((31177-1)/433) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime433,h433,True.intro⟩

theorem prime33851 : Nat.Prime 33851 := by
  apply prime_of_checked 33851 2 [2,5,5,677] (by decide +kernel)
  · exact @power_one 33851 2 (33851-1) [false,true,false,true,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 33851)^((33851-1)/2) ≠ 1 :=
      @power_ne_one 33851 2 ((33851-1)/2) [true,false,true,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 33851)^((33851-1)/5) ≠ 1 :=
      @power_ne_one 33851 2 ((33851-1)/5) [false,true,false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h677 : (2 : ZMod 33851)^((33851-1)/677) ≠ 1 :=
      @power_ne_one 33851 2 ((33851-1)/677) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime677,h677,True.intro⟩

theorem prime36541 : Nat.Prime 36541 := by
  apply prime_of_checked 36541 10 [2,2,3,3,5,7,29] (by decide +kernel)
  · exact @power_one 36541 10 (36541-1) [false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 36541)^((36541-1)/2) ≠ 1 :=
      @power_ne_one 36541 10 ((36541-1)/2) [false,true,true,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 36541)^((36541-1)/3) ≠ 1 :=
      @power_ne_one 36541 10 ((36541-1)/3) [false,false,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 36541)^((36541-1)/5) ≠ 1 :=
      @power_ne_one 36541 10 ((36541-1)/5) [false,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 36541)^((36541-1)/7) ≠ 1 :=
      @power_ne_one 36541 10 ((36541-1)/7) [false,false,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (10 : ZMod 36541)^((36541-1)/29) ≠ 1 :=
      @power_ne_one 36541 10 ((36541-1)/29) [false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime29,h29,True.intro⟩

theorem prime37441 : Nat.Prime 37441 := by
  apply prime_of_checked 37441 17 [2,2,2,2,2,2,3,3,5,13] (by decide +kernel)
  · exact @power_one 37441 17 (37441-1) [false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 37441)^((37441-1)/2) ≠ 1 :=
      @power_ne_one 37441 17 ((37441-1)/2) [false,false,false,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 37441)^((37441-1)/3) ≠ 1 :=
      @power_ne_one 37441 17 ((37441-1)/3) [false,false,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 37441)^((37441-1)/5) ≠ 1 :=
      @power_ne_one 37441 17 ((37441-1)/5) [false,false,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 37441)^((37441-1)/13) ≠ 1 :=
      @power_ne_one 37441 17 ((37441-1)/13) [false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime13,h13,True.intro⟩

theorem prime38083 : Nat.Prime 38083 := by
  apply prime_of_checked 38083 3 [2,3,11,577] (by decide +kernel)
  · exact @power_one 38083 3 (38083-1) [false,true,false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 38083)^((38083-1)/2) ≠ 1 :=
      @power_ne_one 38083 3 ((38083-1)/2) [true,false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 38083)^((38083-1)/3) ≠ 1 :=
      @power_ne_one 38083 3 ((38083-1)/3) [false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 38083)^((38083-1)/11) ≠ 1 :=
      @power_ne_one 38083 3 ((38083-1)/11) [false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h577 : (3 : ZMod 38083)^((38083-1)/577) ≠ 1 :=
      @power_ne_one 38083 3 ((38083-1)/577) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime577,h577,True.intro⟩

end A154258.ThreePrime428339
