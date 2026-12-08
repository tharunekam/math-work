import Mathlib
import ThreePrime71503C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime3371 : Nat.Prime 3371 := by
  apply prime_of_checked 3371 2 [2,5,337] (by decide +kernel)
  · exact @power_one 3371 2 (3371-1) [false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3371)^((3371-1)/2) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/2) [true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3371)^((3371-1)/5) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/5) [false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 3371)^((3371-1)/337) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/337) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime337,h337,True.intro⟩

theorem prime3413 : Nat.Prime 3413 := by
  apply prime_of_checked 3413 2 [2,2,853] (by decide +kernel)
  · exact @power_one 3413 2 (3413-1) [false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3413)^((3413-1)/2) ≠ 1 :=
      @power_ne_one 3413 2 ((3413-1)/2) [false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (2 : ZMod 3413)^((3413-1)/853) ≠ 1 :=
      @power_ne_one 3413 2 ((3413-1)/853) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime853,h853,True.intro⟩

theorem prime3547 : Nat.Prime 3547 := by
  apply prime_of_checked 3547 2 [2,3,3,197] (by decide +kernel)
  · exact @power_one 3547 2 (3547-1) [false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3547)^((3547-1)/2) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/2) [true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3547)^((3547-1)/3) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/3) [false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 3547)^((3547-1)/197) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/197) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime197,h197,True.intro⟩

theorem prime3613 : Nat.Prime 3613 := by
  apply prime_of_checked 3613 2 [2,2,3,7,43] (by decide +kernel)
  · exact @power_one 3613 2 (3613-1) [false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3613)^((3613-1)/2) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/2) [false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3613)^((3613-1)/3) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/3) [false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3613)^((3613-1)/7) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/7) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 3613)^((3613-1)/43) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/43) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime43,h43,True.intro⟩

theorem prime3701 : Nat.Prime 3701 := by
  apply prime_of_checked 3701 2 [2,2,5,5,37] (by decide +kernel)
  · exact @power_one 3701 2 (3701-1) [false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3701)^((3701-1)/2) ≠ 1 :=
      @power_ne_one 3701 2 ((3701-1)/2) [false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3701)^((3701-1)/5) ≠ 1 :=
      @power_ne_one 3701 2 ((3701-1)/5) [false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 3701)^((3701-1)/37) ≠ 1 :=
      @power_ne_one 3701 2 ((3701-1)/37) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime37,h37,True.intro⟩

theorem prime3761 : Nat.Prime 3761 := by
  apply prime_of_checked 3761 3 [2,2,2,2,5,47] (by decide +kernel)
  · exact @power_one 3761 3 (3761-1) [false,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3761)^((3761-1)/2) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/2) [false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3761)^((3761-1)/5) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/5) [false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 3761)^((3761-1)/47) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/47) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime47,h47,True.intro⟩

theorem prime4177 : Nat.Prime 4177 := by
  apply prime_of_checked 4177 5 [2,2,2,2,3,3,29] (by decide +kernel)
  · exact @power_one 4177 5 (4177-1) [false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4177)^((4177-1)/2) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/2) [false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4177)^((4177-1)/3) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/3) [false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 4177)^((4177-1)/29) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/29) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime4201 : Nat.Prime 4201 := by
  apply prime_of_checked 4201 11 [2,2,2,3,5,5,7] (by decide +kernel)
  · exact @power_one 4201 11 (4201-1) [false,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 4201)^((4201-1)/2) ≠ 1 :=
      @power_ne_one 4201 11 ((4201-1)/2) [false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 4201)^((4201-1)/3) ≠ 1 :=
      @power_ne_one 4201 11 ((4201-1)/3) [false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 4201)^((4201-1)/5) ≠ 1 :=
      @power_ne_one 4201 11 ((4201-1)/5) [false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 4201)^((4201-1)/7) ≠ 1 :=
      @power_ne_one 4201 11 ((4201-1)/7) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

theorem prime4339 : Nat.Prime 4339 := by
  apply prime_of_checked 4339 10 [2,3,3,241] (by decide +kernel)
  · exact @power_one 4339 10 (4339-1) [false,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 4339)^((4339-1)/2) ≠ 1 :=
      @power_ne_one 4339 10 ((4339-1)/2) [true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 4339)^((4339-1)/3) ≠ 1 :=
      @power_ne_one 4339 10 ((4339-1)/3) [false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (10 : ZMod 4339)^((4339-1)/241) ≠ 1 :=
      @power_ne_one 4339 10 ((4339-1)/241) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime241,h241,True.intro⟩

theorem prime4799 : Nat.Prime 4799 := by
  apply prime_of_checked 4799 7 [2,2399] (by decide +kernel)
  · exact @power_one 4799 7 (4799-1) [false,true,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4799)^((4799-1)/2) ≠ 1 :=
      @power_ne_one 4799 7 ((4799-1)/2) [true,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2399 : (7 : ZMod 4799)^((4799-1)/2399) ≠ 1 :=
      @power_ne_one 4799 7 ((4799-1)/2399) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2399,h2399,True.intro⟩

theorem prime5281 : Nat.Prime 5281 := by
  apply prime_of_checked 5281 7 [2,2,2,2,2,3,5,11] (by decide +kernel)
  · exact @power_one 5281 7 (5281-1) [false,false,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5281)^((5281-1)/2) ≠ 1 :=
      @power_ne_one 5281 7 ((5281-1)/2) [false,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5281)^((5281-1)/3) ≠ 1 :=
      @power_ne_one 5281 7 ((5281-1)/3) [false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5281)^((5281-1)/5) ≠ 1 :=
      @power_ne_one 5281 7 ((5281-1)/5) [false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 5281)^((5281-1)/11) ≠ 1 :=
      @power_ne_one 5281 7 ((5281-1)/11) [false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime5399 : Nat.Prime 5399 := by
  apply prime_of_checked 5399 7 [2,2699] (by decide +kernel)
  · exact @power_one 5399 7 (5399-1) [false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5399)^((5399-1)/2) ≠ 1 :=
      @power_ne_one 5399 7 ((5399-1)/2) [true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2699 : (7 : ZMod 5399)^((5399-1)/2699) ≠ 1 :=
      @power_ne_one 5399 7 ((5399-1)/2699) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2699,h2699,True.intro⟩

theorem prime5717 : Nat.Prime 5717 := by
  apply prime_of_checked 5717 2 [2,2,1429] (by decide +kernel)
  · exact @power_one 5717 2 (5717-1) [false,false,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5717)^((5717-1)/2) ≠ 1 :=
      @power_ne_one 5717 2 ((5717-1)/2) [false,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (2 : ZMod 5717)^((5717-1)/1429) ≠ 1 :=
      @power_ne_one 5717 2 ((5717-1)/1429) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1429,h1429,True.intro⟩

theorem prime5821 : Nat.Prime 5821 := by
  apply prime_of_checked 5821 6 [2,2,3,5,97] (by decide +kernel)
  · exact @power_one 5821 6 (5821-1) [false,false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5821)^((5821-1)/2) ≠ 1 :=
      @power_ne_one 5821 6 ((5821-1)/2) [false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5821)^((5821-1)/3) ≠ 1 :=
      @power_ne_one 5821 6 ((5821-1)/3) [false,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 5821)^((5821-1)/5) ≠ 1 :=
      @power_ne_one 5821 6 ((5821-1)/5) [false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (6 : ZMod 5821)^((5821-1)/97) ≠ 1 :=
      @power_ne_one 5821 6 ((5821-1)/97) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime97,h97,True.intro⟩

theorem prime6047 : Nat.Prime 6047 := by
  apply prime_of_checked 6047 5 [2,3023] (by decide +kernel)
  · exact @power_one 6047 5 (6047-1) [false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6047)^((6047-1)/2) ≠ 1 :=
      @power_ne_one 6047 5 ((6047-1)/2) [true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3023 : (5 : ZMod 6047)^((6047-1)/3023) ≠ 1 :=
      @power_ne_one 6047 5 ((6047-1)/3023) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3023,h3023,True.intro⟩

theorem prime6197 : Nat.Prime 6197 := by
  apply prime_of_checked 6197 2 [2,2,1549] (by decide +kernel)
  · exact @power_one 6197 2 (6197-1) [false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6197)^((6197-1)/2) ≠ 1 :=
      @power_ne_one 6197 2 ((6197-1)/2) [false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1549 : (2 : ZMod 6197)^((6197-1)/1549) ≠ 1 :=
      @power_ne_one 6197 2 ((6197-1)/1549) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1549,h1549,True.intro⟩

theorem prime6449 : Nat.Prime 6449 := by
  apply prime_of_checked 6449 3 [2,2,2,2,13,31] (by decide +kernel)
  · exact @power_one 6449 3 (6449-1) [false,false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6449)^((6449-1)/2) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/2) [false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 6449)^((6449-1)/13) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/13) [false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 6449)^((6449-1)/31) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/31) [false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime31,h31,True.intro⟩

theorem prime6673 : Nat.Prime 6673 := by
  apply prime_of_checked 6673 5 [2,2,2,2,3,139] (by decide +kernel)
  · exact @power_one 6673 5 (6673-1) [false,false,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6673)^((6673-1)/2) ≠ 1 :=
      @power_ne_one 6673 5 ((6673-1)/2) [false,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6673)^((6673-1)/3) ≠ 1 :=
      @power_ne_one 6673 5 ((6673-1)/3) [false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 6673)^((6673-1)/139) ≠ 1 :=
      @power_ne_one 6673 5 ((6673-1)/139) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime139,h139,True.intro⟩

theorem prime6791 : Nat.Prime 6791 := by
  apply prime_of_checked 6791 7 [2,5,7,97] (by decide +kernel)
  · exact @power_one 6791 7 (6791-1) [false,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 6791)^((6791-1)/2) ≠ 1 :=
      @power_ne_one 6791 7 ((6791-1)/2) [true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 6791)^((6791-1)/5) ≠ 1 :=
      @power_ne_one 6791 7 ((6791-1)/5) [false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 6791)^((6791-1)/7) ≠ 1 :=
      @power_ne_one 6791 7 ((6791-1)/7) [false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (7 : ZMod 6791)^((6791-1)/97) ≠ 1 :=
      @power_ne_one 6791 7 ((6791-1)/97) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime97,h97,True.intro⟩

theorem prime7219 : Nat.Prime 7219 := by
  apply prime_of_checked 7219 2 [2,3,3,401] (by decide +kernel)
  · exact @power_one 7219 2 (7219-1) [false,true,false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7219)^((7219-1)/2) ≠ 1 :=
      @power_ne_one 7219 2 ((7219-1)/2) [true,false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7219)^((7219-1)/3) ≠ 1 :=
      @power_ne_one 7219 2 ((7219-1)/3) [false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h401 : (2 : ZMod 7219)^((7219-1)/401) ≠ 1 :=
      @power_ne_one 7219 2 ((7219-1)/401) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime401,h401,True.intro⟩

theorem prime7523 : Nat.Prime 7523 := by
  apply prime_of_checked 7523 2 [2,3761] (by decide +kernel)
  · exact @power_one 7523 2 (7523-1) [false,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7523)^((7523-1)/2) ≠ 1 :=
      @power_ne_one 7523 2 ((7523-1)/2) [true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3761 : (2 : ZMod 7523)^((7523-1)/3761) ≠ 1 :=
      @power_ne_one 7523 2 ((7523-1)/3761) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3761,h3761,True.intro⟩

theorem prime8111 : Nat.Prime 8111 := by
  apply prime_of_checked 8111 11 [2,5,811] (by decide +kernel)
  · exact @power_one 8111 11 (8111-1) [false,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8111)^((8111-1)/2) ≠ 1 :=
      @power_ne_one 8111 11 ((8111-1)/2) [true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8111)^((8111-1)/5) ≠ 1 :=
      @power_ne_one 8111 11 ((8111-1)/5) [false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h811 : (11 : ZMod 8111)^((8111-1)/811) ≠ 1 :=
      @power_ne_one 8111 11 ((8111-1)/811) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime811,h811,True.intro⟩

theorem prime8663 : Nat.Prime 8663 := by
  apply prime_of_checked 8663 5 [2,61,71] (by decide +kernel)
  · exact @power_one 8663 5 (8663-1) [false,true,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8663)^((8663-1)/2) ≠ 1 :=
      @power_ne_one 8663 5 ((8663-1)/2) [true,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 8663)^((8663-1)/61) ≠ 1 :=
      @power_ne_one 8663 5 ((8663-1)/61) [false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 8663)^((8663-1)/71) ≠ 1 :=
      @power_ne_one 8663 5 ((8663-1)/71) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime61,h61,prime71,h71,True.intro⟩

theorem prime8779 : Nat.Prime 8779 := by
  apply prime_of_checked 8779 11 [2,3,7,11,19] (by decide +kernel)
  · exact @power_one 8779 11 (8779-1) [false,true,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8779)^((8779-1)/2) ≠ 1 :=
      @power_ne_one 8779 11 ((8779-1)/2) [true,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8779)^((8779-1)/3) ≠ 1 :=
      @power_ne_one 8779 11 ((8779-1)/3) [false,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 8779)^((8779-1)/7) ≠ 1 :=
      @power_ne_one 8779 11 ((8779-1)/7) [false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 8779)^((8779-1)/11) ≠ 1 :=
      @power_ne_one 8779 11 ((8779-1)/11) [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 8779)^((8779-1)/19) ≠ 1 :=
      @power_ne_one 8779 11 ((8779-1)/19) [false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime19,h19,True.intro⟩

theorem prime8929 : Nat.Prime 8929 := by
  apply prime_of_checked 8929 11 [2,2,2,2,2,3,3,31] (by decide +kernel)
  · exact @power_one 8929 11 (8929-1) [false,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8929)^((8929-1)/2) ≠ 1 :=
      @power_ne_one 8929 11 ((8929-1)/2) [false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8929)^((8929-1)/3) ≠ 1 :=
      @power_ne_one 8929 11 ((8929-1)/3) [false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (11 : ZMod 8929)^((8929-1)/31) ≠ 1 :=
      @power_ne_one 8929 11 ((8929-1)/31) [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime31,h31,True.intro⟩

theorem prime9539 : Nat.Prime 9539 := by
  apply prime_of_checked 9539 2 [2,19,251] (by decide +kernel)
  · exact @power_one 9539 2 (9539-1) [false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9539)^((9539-1)/2) ≠ 1 :=
      @power_ne_one 9539 2 ((9539-1)/2) [true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 9539)^((9539-1)/19) ≠ 1 :=
      @power_ne_one 9539 2 ((9539-1)/19) [false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (2 : ZMod 9539)^((9539-1)/251) ≠ 1 :=
      @power_ne_one 9539 2 ((9539-1)/251) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime251,h251,True.intro⟩

theorem prime9689 : Nat.Prime 9689 := by
  apply prime_of_checked 9689 3 [2,2,2,7,173] (by decide +kernel)
  · exact @power_one 9689 3 (9689-1) [false,false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9689)^((9689-1)/2) ≠ 1 :=
      @power_ne_one 9689 3 ((9689-1)/2) [false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 9689)^((9689-1)/7) ≠ 1 :=
      @power_ne_one 9689 3 ((9689-1)/7) [false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (3 : ZMod 9689)^((9689-1)/173) ≠ 1 :=
      @power_ne_one 9689 3 ((9689-1)/173) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime173,h173,True.intro⟩

theorem prime9719 : Nat.Prime 9719 := by
  apply prime_of_checked 9719 17 [2,43,113] (by decide +kernel)
  · exact @power_one 9719 17 (9719-1) [false,true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 9719)^((9719-1)/2) ≠ 1 :=
      @power_ne_one 9719 17 ((9719-1)/2) [true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (17 : ZMod 9719)^((9719-1)/43) ≠ 1 :=
      @power_ne_one 9719 17 ((9719-1)/43) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (17 : ZMod 9719)^((9719-1)/113) ≠ 1 :=
      @power_ne_one 9719 17 ((9719-1)/113) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime113,h113,True.intro⟩

theorem prime9949 : Nat.Prime 9949 := by
  apply prime_of_checked 9949 2 [2,2,3,829] (by decide +kernel)
  · exact @power_one 9949 2 (9949-1) [false,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9949)^((9949-1)/2) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/2) [false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 9949)^((9949-1)/3) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/3) [false,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h829 : (2 : ZMod 9949)^((9949-1)/829) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/829) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime829,h829,True.intro⟩

theorem prime10159 : Nat.Prime 10159 := by
  apply prime_of_checked 10159 3 [2,3,1693] (by decide +kernel)
  · exact @power_one 10159 3 (10159-1) [false,true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10159)^((10159-1)/2) ≠ 1 :=
      @power_ne_one 10159 3 ((10159-1)/2) [true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10159)^((10159-1)/3) ≠ 1 :=
      @power_ne_one 10159 3 ((10159-1)/3) [false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1693 : (3 : ZMod 10159)^((10159-1)/1693) ≠ 1 :=
      @power_ne_one 10159 3 ((10159-1)/1693) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1693,h1693,True.intro⟩

theorem prime10799 : Nat.Prime 10799 := by
  apply prime_of_checked 10799 19 [2,5399] (by decide +kernel)
  · exact @power_one 10799 19 (10799-1) [false,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 10799)^((10799-1)/2) ≠ 1 :=
      @power_ne_one 10799 19 ((10799-1)/2) [true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5399 : (19 : ZMod 10799)^((10799-1)/5399) ≠ 1 :=
      @power_ne_one 10799 19 ((10799-1)/5399) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5399,h5399,True.intro⟩

theorem prime10831 : Nat.Prime 10831 := by
  apply prime_of_checked 10831 7 [2,3,5,19,19] (by decide +kernel)
  · exact @power_one 10831 7 (10831-1) [false,true,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 10831)^((10831-1)/2) ≠ 1 :=
      @power_ne_one 10831 7 ((10831-1)/2) [true,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 10831)^((10831-1)/3) ≠ 1 :=
      @power_ne_one 10831 7 ((10831-1)/3) [false,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 10831)^((10831-1)/5) ≠ 1 :=
      @power_ne_one 10831 7 ((10831-1)/5) [false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 10831)^((10831-1)/19) ≠ 1 :=
      @power_ne_one 10831 7 ((10831-1)/19) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19,h19,prime19,h19,True.intro⟩

theorem prime11113 : Nat.Prime 11113 := by
  apply prime_of_checked 11113 13 [2,2,2,3,463] (by decide +kernel)
  · exact @power_one 11113 13 (11113-1) [false,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 11113)^((11113-1)/2) ≠ 1 :=
      @power_ne_one 11113 13 ((11113-1)/2) [false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 11113)^((11113-1)/3) ≠ 1 :=
      @power_ne_one 11113 13 ((11113-1)/3) [false,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (13 : ZMod 11113)^((11113-1)/463) ≠ 1 :=
      @power_ne_one 11113 13 ((11113-1)/463) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime463,h463,True.intro⟩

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

theorem prime12613 : Nat.Prime 12613 := by
  apply prime_of_checked 12613 2 [2,2,3,1051] (by decide +kernel)
  · exact @power_one 12613 2 (12613-1) [false,false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12613)^((12613-1)/2) ≠ 1 :=
      @power_ne_one 12613 2 ((12613-1)/2) [false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12613)^((12613-1)/3) ≠ 1 :=
      @power_ne_one 12613 2 ((12613-1)/3) [false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1051 : (2 : ZMod 12613)^((12613-1)/1051) ≠ 1 :=
      @power_ne_one 12613 2 ((12613-1)/1051) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1051,h1051,True.intro⟩

theorem prime12781 : Nat.Prime 12781 := by
  apply prime_of_checked 12781 2 [2,2,3,3,5,71] (by decide +kernel)
  · exact @power_one 12781 2 (12781-1) [false,false,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12781)^((12781-1)/2) ≠ 1 :=
      @power_ne_one 12781 2 ((12781-1)/2) [false,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12781)^((12781-1)/3) ≠ 1 :=
      @power_ne_one 12781 2 ((12781-1)/3) [false,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12781)^((12781-1)/5) ≠ 1 :=
      @power_ne_one 12781 2 ((12781-1)/5) [false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 12781)^((12781-1)/71) ≠ 1 :=
      @power_ne_one 12781 2 ((12781-1)/71) [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime71,h71,True.intro⟩

theorem prime12899 : Nat.Prime 12899 := by
  apply prime_of_checked 12899 2 [2,6449] (by decide +kernel)
  · exact @power_one 12899 2 (12899-1) [false,true,false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12899)^((12899-1)/2) ≠ 1 :=
      @power_ne_one 12899 2 ((12899-1)/2) [true,false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6449 : (2 : ZMod 12899)^((12899-1)/6449) ≠ 1 :=
      @power_ne_one 12899 2 ((12899-1)/6449) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime6449,h6449,True.intro⟩

theorem prime13033 : Nat.Prime 13033 := by
  apply prime_of_checked 13033 5 [2,2,2,3,3,181] (by decide +kernel)
  · exact @power_one 13033 5 (13033-1) [false,false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13033)^((13033-1)/2) ≠ 1 :=
      @power_ne_one 13033 5 ((13033-1)/2) [false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13033)^((13033-1)/3) ≠ 1 :=
      @power_ne_one 13033 5 ((13033-1)/3) [false,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 13033)^((13033-1)/181) ≠ 1 :=
      @power_ne_one 13033 5 ((13033-1)/181) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime181,h181,True.intro⟩

theorem prime13297 : Nat.Prime 13297 := by
  apply prime_of_checked 13297 5 [2,2,2,2,3,277] (by decide +kernel)
  · exact @power_one 13297 5 (13297-1) [false,false,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13297)^((13297-1)/2) ≠ 1 :=
      @power_ne_one 13297 5 ((13297-1)/2) [false,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13297)^((13297-1)/3) ≠ 1 :=
      @power_ne_one 13297 5 ((13297-1)/3) [false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (5 : ZMod 13297)^((13297-1)/277) ≠ 1 :=
      @power_ne_one 13297 5 ((13297-1)/277) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime277,h277,True.intro⟩

theorem prime13679 : Nat.Prime 13679 := by
  apply prime_of_checked 13679 7 [2,7,977] (by decide +kernel)
  · exact @power_one 13679 7 (13679-1) [false,true,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 13679)^((13679-1)/2) ≠ 1 :=
      @power_ne_one 13679 7 ((13679-1)/2) [true,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 13679)^((13679-1)/7) ≠ 1 :=
      @power_ne_one 13679 7 ((13679-1)/7) [false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h977 : (7 : ZMod 13679)^((13679-1)/977) ≠ 1 :=
      @power_ne_one 13679 7 ((13679-1)/977) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime977,h977,True.intro⟩

end A154258.ThreePrime71503
