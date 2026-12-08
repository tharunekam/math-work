import Mathlib
import ThreePrime327583C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime3433 : Nat.Prime 3433 := by
  apply prime_of_checked 3433 5 [2,2,2,3,11,13] (by decide +kernel)
  · exact @power_one 3433 5 (3433-1) [false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3433)^((3433-1)/2) ≠ 1 :=
      @power_ne_one 3433 5 ((3433-1)/2) [false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3433)^((3433-1)/3) ≠ 1 :=
      @power_ne_one 3433 5 ((3433-1)/3) [false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 3433)^((3433-1)/11) ≠ 1 :=
      @power_ne_one 3433 5 ((3433-1)/11) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 3433)^((3433-1)/13) ≠ 1 :=
      @power_ne_one 3433 5 ((3433-1)/13) [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime13,h13,True.intro⟩

theorem prime3449 : Nat.Prime 3449 := by
  apply prime_of_checked 3449 3 [2,2,2,431] (by decide +kernel)
  · exact @power_one 3449 3 (3449-1) [false,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3449)^((3449-1)/2) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/2) [false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (3 : ZMod 3449)^((3449-1)/431) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/431) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime431,h431,True.intro⟩

theorem prime3469 : Nat.Prime 3469 := by
  apply prime_of_checked 3469 2 [2,2,3,17,17] (by decide +kernel)
  · exact @power_one 3469 2 (3469-1) [false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3469)^((3469-1)/2) ≠ 1 :=
      @power_ne_one 3469 2 ((3469-1)/2) [false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3469)^((3469-1)/3) ≠ 1 :=
      @power_ne_one 3469 2 ((3469-1)/3) [false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3469)^((3469-1)/17) ≠ 1 :=
      @power_ne_one 3469 2 ((3469-1)/17) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime17,h17,True.intro⟩

theorem prime3511 : Nat.Prime 3511 := by
  apply prime_of_checked 3511 7 [2,3,3,3,5,13] (by decide +kernel)
  · exact @power_one 3511 7 (3511-1) [false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3511)^((3511-1)/2) ≠ 1 :=
      @power_ne_one 3511 7 ((3511-1)/2) [true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3511)^((3511-1)/3) ≠ 1 :=
      @power_ne_one 3511 7 ((3511-1)/3) [false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 3511)^((3511-1)/5) ≠ 1 :=
      @power_ne_one 3511 7 ((3511-1)/5) [false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 3511)^((3511-1)/13) ≠ 1 :=
      @power_ne_one 3511 7 ((3511-1)/13) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime13,h13,True.intro⟩

theorem prime3529 : Nat.Prime 3529 := by
  apply prime_of_checked 3529 17 [2,2,2,3,3,7,7] (by decide +kernel)
  · exact @power_one 3529 17 (3529-1) [false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 3529)^((3529-1)/2) ≠ 1 :=
      @power_ne_one 3529 17 ((3529-1)/2) [false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 3529)^((3529-1)/3) ≠ 1 :=
      @power_ne_one 3529 17 ((3529-1)/3) [false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 3529)^((3529-1)/7) ≠ 1 :=
      @power_ne_one 3529 17 ((3529-1)/7) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,True.intro⟩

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

theorem prime3671 : Nat.Prime 3671 := by
  apply prime_of_checked 3671 13 [2,5,367] (by decide +kernel)
  · exact @power_one 3671 13 (3671-1) [false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 3671)^((3671-1)/2) ≠ 1 :=
      @power_ne_one 3671 13 ((3671-1)/2) [true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 3671)^((3671-1)/5) ≠ 1 :=
      @power_ne_one 3671 13 ((3671-1)/5) [false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (13 : ZMod 3671)^((3671-1)/367) ≠ 1 :=
      @power_ne_one 3671 13 ((3671-1)/367) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime367,h367,True.intro⟩

theorem prime3697 : Nat.Prime 3697 := by
  apply prime_of_checked 3697 5 [2,2,2,2,3,7,11] (by decide +kernel)
  · exact @power_one 3697 5 (3697-1) [false,false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3697)^((3697-1)/2) ≠ 1 :=
      @power_ne_one 3697 5 ((3697-1)/2) [false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3697)^((3697-1)/3) ≠ 1 :=
      @power_ne_one 3697 5 ((3697-1)/3) [false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3697)^((3697-1)/7) ≠ 1 :=
      @power_ne_one 3697 5 ((3697-1)/7) [false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 3697)^((3697-1)/11) ≠ 1 :=
      @power_ne_one 3697 5 ((3697-1)/11) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime11,h11,True.intro⟩

theorem prime3779 : Nat.Prime 3779 := by
  apply prime_of_checked 3779 2 [2,1889] (by decide +kernel)
  · exact @power_one 3779 2 (3779-1) [false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3779)^((3779-1)/2) ≠ 1 :=
      @power_ne_one 3779 2 ((3779-1)/2) [true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (2 : ZMod 3779)^((3779-1)/1889) ≠ 1 :=
      @power_ne_one 3779 2 ((3779-1)/1889) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1889,h1889,True.intro⟩

theorem prime3929 : Nat.Prime 3929 := by
  apply prime_of_checked 3929 3 [2,2,2,491] (by decide +kernel)
  · exact @power_one 3929 3 (3929-1) [false,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3929)^((3929-1)/2) ≠ 1 :=
      @power_ne_one 3929 3 ((3929-1)/2) [false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (3 : ZMod 3929)^((3929-1)/491) ≠ 1 :=
      @power_ne_one 3929 3 ((3929-1)/491) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime491,h491,True.intro⟩

theorem prime4093 : Nat.Prime 4093 := by
  apply prime_of_checked 4093 2 [2,2,3,11,31] (by decide +kernel)
  · exact @power_one 4093 2 (4093-1) [false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4093)^((4093-1)/2) ≠ 1 :=
      @power_ne_one 4093 2 ((4093-1)/2) [false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4093)^((4093-1)/3) ≠ 1 :=
      @power_ne_one 4093 2 ((4093-1)/3) [false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 4093)^((4093-1)/11) ≠ 1 :=
      @power_ne_one 4093 2 ((4093-1)/11) [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 4093)^((4093-1)/31) ≠ 1 :=
      @power_ne_one 4093 2 ((4093-1)/31) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime31,h31,True.intro⟩

theorem prime4129 : Nat.Prime 4129 := by
  apply prime_of_checked 4129 13 [2,2,2,2,2,3,43] (by decide +kernel)
  · exact @power_one 4129 13 (4129-1) [false,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 4129)^((4129-1)/2) ≠ 1 :=
      @power_ne_one 4129 13 ((4129-1)/2) [false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 4129)^((4129-1)/3) ≠ 1 :=
      @power_ne_one 4129 13 ((4129-1)/3) [false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (13 : ZMod 4129)^((4129-1)/43) ≠ 1 :=
      @power_ne_one 4129 13 ((4129-1)/43) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime43,h43,True.intro⟩

theorem prime4159 : Nat.Prime 4159 := by
  apply prime_of_checked 4159 3 [2,3,3,3,7,11] (by decide +kernel)
  · exact @power_one 4159 3 (4159-1) [false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4159)^((4159-1)/2) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/2) [true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4159)^((4159-1)/3) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/3) [false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4159)^((4159-1)/7) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/7) [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 4159)^((4159-1)/11) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/11) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime11,h11,True.intro⟩

theorem prime4231 : Nat.Prime 4231 := by
  apply prime_of_checked 4231 3 [2,3,3,5,47] (by decide +kernel)
  · exact @power_one 4231 3 (4231-1) [false,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4231)^((4231-1)/2) ≠ 1 :=
      @power_ne_one 4231 3 ((4231-1)/2) [true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4231)^((4231-1)/3) ≠ 1 :=
      @power_ne_one 4231 3 ((4231-1)/3) [false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 4231)^((4231-1)/5) ≠ 1 :=
      @power_ne_one 4231 3 ((4231-1)/5) [false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 4231)^((4231-1)/47) ≠ 1 :=
      @power_ne_one 4231 3 ((4231-1)/47) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime47,h47,True.intro⟩

theorem prime4373 : Nat.Prime 4373 := by
  apply prime_of_checked 4373 2 [2,2,1093] (by decide +kernel)
  · exact @power_one 4373 2 (4373-1) [false,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4373)^((4373-1)/2) ≠ 1 :=
      @power_ne_one 4373 2 ((4373-1)/2) [false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1093 : (2 : ZMod 4373)^((4373-1)/1093) ≠ 1 :=
      @power_ne_one 4373 2 ((4373-1)/1093) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1093,h1093,True.intro⟩

theorem prime4603 : Nat.Prime 4603 := by
  apply prime_of_checked 4603 2 [2,3,13,59] (by decide +kernel)
  · exact @power_one 4603 2 (4603-1) [false,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4603)^((4603-1)/2) ≠ 1 :=
      @power_ne_one 4603 2 ((4603-1)/2) [true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4603)^((4603-1)/3) ≠ 1 :=
      @power_ne_one 4603 2 ((4603-1)/3) [false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 4603)^((4603-1)/13) ≠ 1 :=
      @power_ne_one 4603 2 ((4603-1)/13) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 4603)^((4603-1)/59) ≠ 1 :=
      @power_ne_one 4603 2 ((4603-1)/59) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime59,h59,True.intro⟩

theorem prime4729 : Nat.Prime 4729 := by
  apply prime_of_checked 4729 17 [2,2,2,3,197] (by decide +kernel)
  · exact @power_one 4729 17 (4729-1) [false,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 4729)^((4729-1)/2) ≠ 1 :=
      @power_ne_one 4729 17 ((4729-1)/2) [false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 4729)^((4729-1)/3) ≠ 1 :=
      @power_ne_one 4729 17 ((4729-1)/3) [false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (17 : ZMod 4729)^((4729-1)/197) ≠ 1 :=
      @power_ne_one 4729 17 ((4729-1)/197) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime197,h197,True.intro⟩

theorem prime4793 : Nat.Prime 4793 := by
  apply prime_of_checked 4793 3 [2,2,2,599] (by decide +kernel)
  · exact @power_one 4793 3 (4793-1) [false,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4793)^((4793-1)/2) ≠ 1 :=
      @power_ne_one 4793 3 ((4793-1)/2) [false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h599 : (3 : ZMod 4793)^((4793-1)/599) ≠ 1 :=
      @power_ne_one 4793 3 ((4793-1)/599) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime599,h599,True.intro⟩

theorem prime4877 : Nat.Prime 4877 := by
  apply prime_of_checked 4877 2 [2,2,23,53] (by decide +kernel)
  · exact @power_one 4877 2 (4877-1) [false,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4877)^((4877-1)/2) ≠ 1 :=
      @power_ne_one 4877 2 ((4877-1)/2) [false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 4877)^((4877-1)/23) ≠ 1 :=
      @power_ne_one 4877 2 ((4877-1)/23) [false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 4877)^((4877-1)/53) ≠ 1 :=
      @power_ne_one 4877 2 ((4877-1)/53) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23,h23,prime53,h53,True.intro⟩

theorem prime5011 : Nat.Prime 5011 := by
  apply prime_of_checked 5011 2 [2,3,5,167] (by decide +kernel)
  · exact @power_one 5011 2 (5011-1) [false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5011)^((5011-1)/2) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/2) [true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5011)^((5011-1)/3) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/3) [false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5011)^((5011-1)/5) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/5) [false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 5011)^((5011-1)/167) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/167) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime167,h167,True.intro⟩

theorem prime5051 : Nat.Prime 5051 := by
  apply prime_of_checked 5051 2 [2,5,5,101] (by decide +kernel)
  · exact @power_one 5051 2 (5051-1) [false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5051)^((5051-1)/2) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/2) [true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5051)^((5051-1)/5) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/5) [false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 5051)^((5051-1)/101) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/101) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime101,h101,True.intro⟩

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

theorem prime5479 : Nat.Prime 5479 := by
  apply prime_of_checked 5479 3 [2,3,11,83] (by decide +kernel)
  · exact @power_one 5479 3 (5479-1) [false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5479)^((5479-1)/2) ≠ 1 :=
      @power_ne_one 5479 3 ((5479-1)/2) [true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5479)^((5479-1)/3) ≠ 1 :=
      @power_ne_one 5479 3 ((5479-1)/3) [false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 5479)^((5479-1)/11) ≠ 1 :=
      @power_ne_one 5479 3 ((5479-1)/11) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 5479)^((5479-1)/83) ≠ 1 :=
      @power_ne_one 5479 3 ((5479-1)/83) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime83,h83,True.intro⟩

theorem prime5839 : Nat.Prime 5839 := by
  apply prime_of_checked 5839 6 [2,3,7,139] (by decide +kernel)
  · exact @power_one 5839 6 (5839-1) [false,true,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5839)^((5839-1)/2) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/2) [true,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5839)^((5839-1)/3) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/3) [false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 5839)^((5839-1)/7) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/7) [false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (6 : ZMod 5839)^((5839-1)/139) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/139) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime139,h139,True.intro⟩

theorem prime5927 : Nat.Prime 5927 := by
  apply prime_of_checked 5927 5 [2,2963] (by decide +kernel)
  · exact @power_one 5927 5 (5927-1) [false,true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5927)^((5927-1)/2) ≠ 1 :=
      @power_ne_one 5927 5 ((5927-1)/2) [true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2963 : (5 : ZMod 5927)^((5927-1)/2963) ≠ 1 :=
      @power_ne_one 5927 5 ((5927-1)/2963) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2963,h2963,True.intro⟩

theorem prime6053 : Nat.Prime 6053 := by
  apply prime_of_checked 6053 2 [2,2,17,89] (by decide +kernel)
  · exact @power_one 6053 2 (6053-1) [false,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6053)^((6053-1)/2) ≠ 1 :=
      @power_ne_one 6053 2 ((6053-1)/2) [false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 6053)^((6053-1)/17) ≠ 1 :=
      @power_ne_one 6053 2 ((6053-1)/17) [false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 6053)^((6053-1)/89) ≠ 1 :=
      @power_ne_one 6053 2 ((6053-1)/89) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime89,h89,True.intro⟩

theorem prime6547 : Nat.Prime 6547 := by
  apply prime_of_checked 6547 2 [2,3,1091] (by decide +kernel)
  · exact @power_one 6547 2 (6547-1) [false,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6547)^((6547-1)/2) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/2) [true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6547)^((6547-1)/3) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1091 : (2 : ZMod 6547)^((6547-1)/1091) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/1091) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1091,h1091,True.intro⟩

theorem prime6719 : Nat.Prime 6719 := by
  apply prime_of_checked 6719 11 [2,3359] (by decide +kernel)
  · exact @power_one 6719 11 (6719-1) [false,true,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 6719)^((6719-1)/2) ≠ 1 :=
      @power_ne_one 6719 11 ((6719-1)/2) [true,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3359 : (11 : ZMod 6719)^((6719-1)/3359) ≠ 1 :=
      @power_ne_one 6719 11 ((6719-1)/3359) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3359,h3359,True.intro⟩

theorem prime6733 : Nat.Prime 6733 := by
  apply prime_of_checked 6733 2 [2,2,3,3,11,17] (by decide +kernel)
  · exact @power_one 6733 2 (6733-1) [false,false,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6733)^((6733-1)/2) ≠ 1 :=
      @power_ne_one 6733 2 ((6733-1)/2) [false,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6733)^((6733-1)/3) ≠ 1 :=
      @power_ne_one 6733 2 ((6733-1)/3) [false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 6733)^((6733-1)/11) ≠ 1 :=
      @power_ne_one 6733 2 ((6733-1)/11) [false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 6733)^((6733-1)/17) ≠ 1 :=
      @power_ne_one 6733 2 ((6733-1)/17) [false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime17,h17,True.intro⟩

theorem prime6827 : Nat.Prime 6827 := by
  apply prime_of_checked 6827 2 [2,3413] (by decide +kernel)
  · exact @power_one 6827 2 (6827-1) [false,true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6827)^((6827-1)/2) ≠ 1 :=
      @power_ne_one 6827 2 ((6827-1)/2) [true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3413 : (2 : ZMod 6827)^((6827-1)/3413) ≠ 1 :=
      @power_ne_one 6827 2 ((6827-1)/3413) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3413,h3413,True.intro⟩

theorem prime6899 : Nat.Prime 6899 := by
  apply prime_of_checked 6899 2 [2,3449] (by decide +kernel)
  · exact @power_one 6899 2 (6899-1) [false,true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6899)^((6899-1)/2) ≠ 1 :=
      @power_ne_one 6899 2 ((6899-1)/2) [true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3449 : (2 : ZMod 6899)^((6899-1)/3449) ≠ 1 :=
      @power_ne_one 6899 2 ((6899-1)/3449) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3449,h3449,True.intro⟩

theorem prime6959 : Nat.Prime 6959 := by
  apply prime_of_checked 6959 7 [2,7,7,71] (by decide +kernel)
  · exact @power_one 6959 7 (6959-1) [false,true,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 6959)^((6959-1)/2) ≠ 1 :=
      @power_ne_one 6959 7 ((6959-1)/2) [true,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 6959)^((6959-1)/7) ≠ 1 :=
      @power_ne_one 6959 7 ((6959-1)/7) [false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (7 : ZMod 6959)^((6959-1)/71) ≠ 1 :=
      @power_ne_one 6959 7 ((6959-1)/71) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime71,h71,True.intro⟩

theorem prime7451 : Nat.Prime 7451 := by
  apply prime_of_checked 7451 2 [2,5,5,149] (by decide +kernel)
  · exact @power_one 7451 2 (7451-1) [false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7451)^((7451-1)/2) ≠ 1 :=
      @power_ne_one 7451 2 ((7451-1)/2) [true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 7451)^((7451-1)/5) ≠ 1 :=
      @power_ne_one 7451 2 ((7451-1)/5) [false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 7451)^((7451-1)/149) ≠ 1 :=
      @power_ne_one 7451 2 ((7451-1)/149) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime149,h149,True.intro⟩

theorem prime7561 : Nat.Prime 7561 := by
  apply prime_of_checked 7561 13 [2,2,2,3,3,3,5,7] (by decide +kernel)
  · exact @power_one 7561 13 (7561-1) [false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 7561)^((7561-1)/2) ≠ 1 :=
      @power_ne_one 7561 13 ((7561-1)/2) [false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 7561)^((7561-1)/3) ≠ 1 :=
      @power_ne_one 7561 13 ((7561-1)/3) [false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 7561)^((7561-1)/5) ≠ 1 :=
      @power_ne_one 7561 13 ((7561-1)/5) [false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 7561)^((7561-1)/7) ≠ 1 :=
      @power_ne_one 7561 13 ((7561-1)/7) [false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,True.intro⟩

theorem prime8431 : Nat.Prime 8431 := by
  apply prime_of_checked 8431 3 [2,3,5,281] (by decide +kernel)
  · exact @power_one 8431 3 (8431-1) [false,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8431)^((8431-1)/2) ≠ 1 :=
      @power_ne_one 8431 3 ((8431-1)/2) [true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8431)^((8431-1)/3) ≠ 1 :=
      @power_ne_one 8431 3 ((8431-1)/3) [false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8431)^((8431-1)/5) ≠ 1 :=
      @power_ne_one 8431 3 ((8431-1)/5) [false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (3 : ZMod 8431)^((8431-1)/281) ≠ 1 :=
      @power_ne_one 8431 3 ((8431-1)/281) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime281,h281,True.intro⟩

theorem prime8837 : Nat.Prime 8837 := by
  apply prime_of_checked 8837 2 [2,2,47,47] (by decide +kernel)
  · exact @power_one 8837 2 (8837-1) [false,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8837)^((8837-1)/2) ≠ 1 :=
      @power_ne_one 8837 2 ((8837-1)/2) [false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 8837)^((8837-1)/47) ≠ 1 :=
      @power_ne_one 8837 2 ((8837-1)/47) [false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime47,h47,prime47,h47,True.intro⟩

theorem prime8923 : Nat.Prime 8923 := by
  apply prime_of_checked 8923 2 [2,3,1487] (by decide +kernel)
  · exact @power_one 8923 2 (8923-1) [false,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8923)^((8923-1)/2) ≠ 1 :=
      @power_ne_one 8923 2 ((8923-1)/2) [true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8923)^((8923-1)/3) ≠ 1 :=
      @power_ne_one 8923 2 ((8923-1)/3) [false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1487 : (2 : ZMod 8923)^((8923-1)/1487) ≠ 1 :=
      @power_ne_one 8923 2 ((8923-1)/1487) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1487,h1487,True.intro⟩

theorem prime9587 : Nat.Prime 9587 := by
  apply prime_of_checked 9587 2 [2,4793] (by decide +kernel)
  · exact @power_one 9587 2 (9587-1) [false,true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9587)^((9587-1)/2) ≠ 1 :=
      @power_ne_one 9587 2 ((9587-1)/2) [true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4793 : (2 : ZMod 9587)^((9587-1)/4793) ≠ 1 :=
      @power_ne_one 9587 2 ((9587-1)/4793) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime4793,h4793,True.intro⟩

theorem prime10723 : Nat.Prime 10723 := by
  apply prime_of_checked 10723 2 [2,3,1787] (by decide +kernel)
  · exact @power_one 10723 2 (10723-1) [false,true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10723)^((10723-1)/2) ≠ 1 :=
      @power_ne_one 10723 2 ((10723-1)/2) [true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10723)^((10723-1)/3) ≠ 1 :=
      @power_ne_one 10723 2 ((10723-1)/3) [false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1787 : (2 : ZMod 10723)^((10723-1)/1787) ≠ 1 :=
      @power_ne_one 10723 2 ((10723-1)/1787) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1787,h1787,True.intro⟩

theorem prime10847 : Nat.Prime 10847 := by
  apply prime_of_checked 10847 5 [2,11,17,29] (by decide +kernel)
  · exact @power_one 10847 5 (10847-1) [false,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 10847)^((10847-1)/2) ≠ 1 :=
      @power_ne_one 10847 5 ((10847-1)/2) [true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 10847)^((10847-1)/11) ≠ 1 :=
      @power_ne_one 10847 5 ((10847-1)/11) [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 10847)^((10847-1)/17) ≠ 1 :=
      @power_ne_one 10847 5 ((10847-1)/17) [false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 10847)^((10847-1)/29) ≠ 1 :=
      @power_ne_one 10847 5 ((10847-1)/29) [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime17,h17,prime29,h29,True.intro⟩

end A154258.ThreePrime327583
