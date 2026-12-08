import Mathlib
import ThreePrime649529C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime2837 : Nat.Prime 2837 := by
  apply prime_of_checked 2837 2 [2,2,709] (by decide +kernel)
  · exact @power_one 2837 2 (2837-1) [false,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2837)^((2837-1)/2) ≠ 1 :=
      @power_ne_one 2837 2 ((2837-1)/2) [false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h709 : (2 : ZMod 2837)^((2837-1)/709) ≠ 1 :=
      @power_ne_one 2837 2 ((2837-1)/709) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime709,h709,True.intro⟩

theorem prime2969 : Nat.Prime 2969 := by
  apply prime_of_checked 2969 3 [2,2,2,7,53] (by decide +kernel)
  · exact @power_one 2969 3 (2969-1) [false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2969)^((2969-1)/2) ≠ 1 :=
      @power_ne_one 2969 3 ((2969-1)/2) [false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2969)^((2969-1)/7) ≠ 1 :=
      @power_ne_one 2969 3 ((2969-1)/7) [false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 2969)^((2969-1)/53) ≠ 1 :=
      @power_ne_one 2969 3 ((2969-1)/53) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime53,h53,True.intro⟩

theorem prime2971 : Nat.Prime 2971 := by
  apply prime_of_checked 2971 10 [2,3,3,3,5,11] (by decide +kernel)
  · exact @power_one 2971 10 (2971-1) [false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 2971)^((2971-1)/2) ≠ 1 :=
      @power_ne_one 2971 10 ((2971-1)/2) [true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2971)^((2971-1)/3) ≠ 1 :=
      @power_ne_one 2971 10 ((2971-1)/3) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 2971)^((2971-1)/5) ≠ 1 :=
      @power_ne_one 2971 10 ((2971-1)/5) [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 2971)^((2971-1)/11) ≠ 1 :=
      @power_ne_one 2971 10 ((2971-1)/11) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime3023 : Nat.Prime 3023 := by
  apply prime_of_checked 3023 5 [2,1511] (by decide +kernel)
  · exact @power_one 3023 5 (3023-1) [false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3023)^((3023-1)/2) ≠ 1 :=
      @power_ne_one 3023 5 ((3023-1)/2) [true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (5 : ZMod 3023)^((3023-1)/1511) ≠ 1 :=
      @power_ne_one 3023 5 ((3023-1)/1511) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1511,h1511,True.intro⟩

theorem prime3191 : Nat.Prime 3191 := by
  apply prime_of_checked 3191 11 [2,5,11,29] (by decide +kernel)
  · exact @power_one 3191 11 (3191-1) [false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 3191)^((3191-1)/2) ≠ 1 :=
      @power_ne_one 3191 11 ((3191-1)/2) [true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 3191)^((3191-1)/5) ≠ 1 :=
      @power_ne_one 3191 11 ((3191-1)/5) [false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 3191)^((3191-1)/11) ≠ 1 :=
      @power_ne_one 3191 11 ((3191-1)/11) [false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 3191)^((3191-1)/29) ≠ 1 :=
      @power_ne_one 3191 11 ((3191-1)/29) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime29,h29,True.intro⟩

theorem prime3299 : Nat.Prime 3299 := by
  apply prime_of_checked 3299 2 [2,17,97] (by decide +kernel)
  · exact @power_one 3299 2 (3299-1) [false,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3299)^((3299-1)/2) ≠ 1 :=
      @power_ne_one 3299 2 ((3299-1)/2) [true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3299)^((3299-1)/17) ≠ 1 :=
      @power_ne_one 3299 2 ((3299-1)/17) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 3299)^((3299-1)/97) ≠ 1 :=
      @power_ne_one 3299 2 ((3299-1)/97) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime97,h97,True.intro⟩

theorem prime3319 : Nat.Prime 3319 := by
  apply prime_of_checked 3319 6 [2,3,7,79] (by decide +kernel)
  · exact @power_one 3319 6 (3319-1) [false,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 3319)^((3319-1)/2) ≠ 1 :=
      @power_ne_one 3319 6 ((3319-1)/2) [true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3319)^((3319-1)/3) ≠ 1 :=
      @power_ne_one 3319 6 ((3319-1)/3) [false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 3319)^((3319-1)/7) ≠ 1 :=
      @power_ne_one 3319 6 ((3319-1)/7) [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (6 : ZMod 3319)^((3319-1)/79) ≠ 1 :=
      @power_ne_one 3319 6 ((3319-1)/79) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime79,h79,True.intro⟩

theorem prime3457 : Nat.Prime 3457 := by
  apply prime_of_checked 3457 7 [2,2,2,2,2,2,2,3,3,3] (by decide +kernel)
  · exact @power_one 3457 7 (3457-1) [false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3457)^((3457-1)/2) ≠ 1 :=
      @power_ne_one 3457 7 ((3457-1)/2) [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3457)^((3457-1)/3) ≠ 1 :=
      @power_ne_one 3457 7 ((3457-1)/3) [false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime3517 : Nat.Prime 3517 := by
  apply prime_of_checked 3517 2 [2,2,3,293] (by decide +kernel)
  · exact @power_one 3517 2 (3517-1) [false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3517)^((3517-1)/2) ≠ 1 :=
      @power_ne_one 3517 2 ((3517-1)/2) [false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3517)^((3517-1)/3) ≠ 1 :=
      @power_ne_one 3517 2 ((3517-1)/3) [false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 3517)^((3517-1)/293) ≠ 1 :=
      @power_ne_one 3517 2 ((3517-1)/293) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime293,h293,True.intro⟩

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

theorem prime3733 : Nat.Prime 3733 := by
  apply prime_of_checked 3733 2 [2,2,3,311] (by decide +kernel)
  · exact @power_one 3733 2 (3733-1) [false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3733)^((3733-1)/2) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/2) [false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3733)^((3733-1)/3) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/3) [false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 3733)^((3733-1)/311) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/311) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime311,h311,True.intro⟩

theorem prime3793 : Nat.Prime 3793 := by
  apply prime_of_checked 3793 5 [2,2,2,2,3,79] (by decide +kernel)
  · exact @power_one 3793 5 (3793-1) [false,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3793)^((3793-1)/2) ≠ 1 :=
      @power_ne_one 3793 5 ((3793-1)/2) [false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3793)^((3793-1)/3) ≠ 1 :=
      @power_ne_one 3793 5 ((3793-1)/3) [false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 3793)^((3793-1)/79) ≠ 1 :=
      @power_ne_one 3793 5 ((3793-1)/79) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime79,h79,True.intro⟩

theorem prime3947 : Nat.Prime 3947 := by
  apply prime_of_checked 3947 2 [2,1973] (by decide +kernel)
  · exact @power_one 3947 2 (3947-1) [false,true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3947)^((3947-1)/2) ≠ 1 :=
      @power_ne_one 3947 2 ((3947-1)/2) [true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1973 : (2 : ZMod 3947)^((3947-1)/1973) ≠ 1 :=
      @power_ne_one 3947 2 ((3947-1)/1973) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1973,h1973,True.intro⟩

theorem prime3967 : Nat.Prime 3967 := by
  apply prime_of_checked 3967 6 [2,3,661] (by decide +kernel)
  · exact @power_one 3967 6 (3967-1) [false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 3967)^((3967-1)/2) ≠ 1 :=
      @power_ne_one 3967 6 ((3967-1)/2) [true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3967)^((3967-1)/3) ≠ 1 :=
      @power_ne_one 3967 6 ((3967-1)/3) [false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h661 : (6 : ZMod 3967)^((3967-1)/661) ≠ 1 :=
      @power_ne_one 3967 6 ((3967-1)/661) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime661,h661,True.intro⟩

theorem prime4003 : Nat.Prime 4003 := by
  apply prime_of_checked 4003 2 [2,3,23,29] (by decide +kernel)
  · exact @power_one 4003 2 (4003-1) [false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4003)^((4003-1)/2) ≠ 1 :=
      @power_ne_one 4003 2 ((4003-1)/2) [true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4003)^((4003-1)/3) ≠ 1 :=
      @power_ne_one 4003 2 ((4003-1)/3) [false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 4003)^((4003-1)/23) ≠ 1 :=
      @power_ne_one 4003 2 ((4003-1)/23) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 4003)^((4003-1)/29) ≠ 1 :=
      @power_ne_one 4003 2 ((4003-1)/29) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime29,h29,True.intro⟩

theorem prime4057 : Nat.Prime 4057 := by
  apply prime_of_checked 4057 5 [2,2,2,3,13,13] (by decide +kernel)
  · exact @power_one 4057 5 (4057-1) [false,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4057)^((4057-1)/2) ≠ 1 :=
      @power_ne_one 4057 5 ((4057-1)/2) [false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4057)^((4057-1)/3) ≠ 1 :=
      @power_ne_one 4057 5 ((4057-1)/3) [false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 4057)^((4057-1)/13) ≠ 1 :=
      @power_ne_one 4057 5 ((4057-1)/13) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime13,h13,True.intro⟩

theorem prime4091 : Nat.Prime 4091 := by
  apply prime_of_checked 4091 2 [2,5,409] (by decide +kernel)
  · exact @power_one 4091 2 (4091-1) [false,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4091)^((4091-1)/2) ≠ 1 :=
      @power_ne_one 4091 2 ((4091-1)/2) [true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 4091)^((4091-1)/5) ≠ 1 :=
      @power_ne_one 4091 2 ((4091-1)/5) [false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (2 : ZMod 4091)^((4091-1)/409) ≠ 1 :=
      @power_ne_one 4091 2 ((4091-1)/409) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime409,h409,True.intro⟩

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

theorem prime4289 : Nat.Prime 4289 := by
  apply prime_of_checked 4289 3 [2,2,2,2,2,2,67] (by decide +kernel)
  · exact @power_one 4289 3 (4289-1) [false,false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4289)^((4289-1)/2) ≠ 1 :=
      @power_ne_one 4289 3 ((4289-1)/2) [false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 4289)^((4289-1)/67) ≠ 1 :=
      @power_ne_one 4289 3 ((4289-1)/67) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime67,h67,True.intro⟩

theorem prime4391 : Nat.Prime 4391 := by
  apply prime_of_checked 4391 14 [2,5,439] (by decide +kernel)
  · exact @power_one 4391 14 (4391-1) [false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 4391)^((4391-1)/2) ≠ 1 :=
      @power_ne_one 4391 14 ((4391-1)/2) [true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 4391)^((4391-1)/5) ≠ 1 :=
      @power_ne_one 4391 14 ((4391-1)/5) [false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (14 : ZMod 4391)^((4391-1)/439) ≠ 1 :=
      @power_ne_one 4391 14 ((4391-1)/439) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime439,h439,True.intro⟩

theorem prime4621 : Nat.Prime 4621 := by
  apply prime_of_checked 4621 2 [2,2,3,5,7,11] (by decide +kernel)
  · exact @power_one 4621 2 (4621-1) [false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4621)^((4621-1)/2) ≠ 1 :=
      @power_ne_one 4621 2 ((4621-1)/2) [false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4621)^((4621-1)/3) ≠ 1 :=
      @power_ne_one 4621 2 ((4621-1)/3) [false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 4621)^((4621-1)/5) ≠ 1 :=
      @power_ne_one 4621 2 ((4621-1)/5) [false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4621)^((4621-1)/7) ≠ 1 :=
      @power_ne_one 4621 2 ((4621-1)/7) [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 4621)^((4621-1)/11) ≠ 1 :=
      @power_ne_one 4621 2 ((4621-1)/11) [false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime11,h11,True.intro⟩

theorem prime4721 : Nat.Prime 4721 := by
  apply prime_of_checked 4721 6 [2,2,2,2,5,59] (by decide +kernel)
  · exact @power_one 4721 6 (4721-1) [false,false,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 4721)^((4721-1)/2) ≠ 1 :=
      @power_ne_one 4721 6 ((4721-1)/2) [false,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 4721)^((4721-1)/5) ≠ 1 :=
      @power_ne_one 4721 6 ((4721-1)/5) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (6 : ZMod 4721)^((4721-1)/59) ≠ 1 :=
      @power_ne_one 4721 6 ((4721-1)/59) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime59,h59,True.intro⟩

theorem prime4861 : Nat.Prime 4861 := by
  apply prime_of_checked 4861 11 [2,2,3,3,3,3,3,5] (by decide +kernel)
  · exact @power_one 4861 11 (4861-1) [false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 4861)^((4861-1)/2) ≠ 1 :=
      @power_ne_one 4861 11 ((4861-1)/2) [false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 4861)^((4861-1)/3) ≠ 1 :=
      @power_ne_one 4861 11 ((4861-1)/3) [false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 4861)^((4861-1)/5) ≠ 1 :=
      @power_ne_one 4861 11 ((4861-1)/5) [false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime4931 : Nat.Prime 4931 := by
  apply prime_of_checked 4931 6 [2,5,17,29] (by decide +kernel)
  · exact @power_one 4931 6 (4931-1) [false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 4931)^((4931-1)/2) ≠ 1 :=
      @power_ne_one 4931 6 ((4931-1)/2) [true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 4931)^((4931-1)/5) ≠ 1 :=
      @power_ne_one 4931 6 ((4931-1)/5) [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 4931)^((4931-1)/17) ≠ 1 :=
      @power_ne_one 4931 6 ((4931-1)/17) [false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (6 : ZMod 4931)^((4931-1)/29) ≠ 1 :=
      @power_ne_one 4931 6 ((4931-1)/29) [false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime17,h17,prime29,h29,True.intro⟩

theorem prime5009 : Nat.Prime 5009 := by
  apply prime_of_checked 5009 3 [2,2,2,2,313] (by decide +kernel)
  · exact @power_one 5009 3 (5009-1) [false,false,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5009)^((5009-1)/2) ≠ 1 :=
      @power_ne_one 5009 3 ((5009-1)/2) [false,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 5009)^((5009-1)/313) ≠ 1 :=
      @power_ne_one 5009 3 ((5009-1)/313) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime313,h313,True.intro⟩

theorem prime5197 : Nat.Prime 5197 := by
  apply prime_of_checked 5197 7 [2,2,3,433] (by decide +kernel)
  · exact @power_one 5197 7 (5197-1) [false,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5197)^((5197-1)/2) ≠ 1 :=
      @power_ne_one 5197 7 ((5197-1)/2) [false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5197)^((5197-1)/3) ≠ 1 :=
      @power_ne_one 5197 7 ((5197-1)/3) [false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h433 : (7 : ZMod 5197)^((5197-1)/433) ≠ 1 :=
      @power_ne_one 5197 7 ((5197-1)/433) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime433,h433,True.intro⟩

theorem prime5323 : Nat.Prime 5323 := by
  apply prime_of_checked 5323 5 [2,3,887] (by decide +kernel)
  · exact @power_one 5323 5 (5323-1) [false,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5323)^((5323-1)/2) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/2) [true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5323)^((5323-1)/3) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/3) [false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h887 : (5 : ZMod 5323)^((5323-1)/887) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/887) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime887,h887,True.intro⟩

theorem prime5407 : Nat.Prime 5407 := by
  apply prime_of_checked 5407 3 [2,3,17,53] (by decide +kernel)
  · exact @power_one 5407 3 (5407-1) [false,true,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5407)^((5407-1)/2) ≠ 1 :=
      @power_ne_one 5407 3 ((5407-1)/2) [true,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5407)^((5407-1)/3) ≠ 1 :=
      @power_ne_one 5407 3 ((5407-1)/3) [false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 5407)^((5407-1)/17) ≠ 1 :=
      @power_ne_one 5407 3 ((5407-1)/17) [false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 5407)^((5407-1)/53) ≠ 1 :=
      @power_ne_one 5407 3 ((5407-1)/53) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime53,h53,True.intro⟩

theorem prime5413 : Nat.Prime 5413 := by
  apply prime_of_checked 5413 5 [2,2,3,11,41] (by decide +kernel)
  · exact @power_one 5413 5 (5413-1) [false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5413)^((5413-1)/2) ≠ 1 :=
      @power_ne_one 5413 5 ((5413-1)/2) [false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5413)^((5413-1)/3) ≠ 1 :=
      @power_ne_one 5413 5 ((5413-1)/3) [false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 5413)^((5413-1)/11) ≠ 1 :=
      @power_ne_one 5413 5 ((5413-1)/11) [false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 5413)^((5413-1)/41) ≠ 1 :=
      @power_ne_one 5413 5 ((5413-1)/41) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime41,h41,True.intro⟩

theorem prime5417 : Nat.Prime 5417 := by
  apply prime_of_checked 5417 3 [2,2,2,677] (by decide +kernel)
  · exact @power_one 5417 3 (5417-1) [false,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5417)^((5417-1)/2) ≠ 1 :=
      @power_ne_one 5417 3 ((5417-1)/2) [false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h677 : (3 : ZMod 5417)^((5417-1)/677) ≠ 1 :=
      @power_ne_one 5417 3 ((5417-1)/677) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime677,h677,True.intro⟩

theorem prime5657 : Nat.Prime 5657 := by
  apply prime_of_checked 5657 3 [2,2,2,7,101] (by decide +kernel)
  · exact @power_one 5657 3 (5657-1) [false,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5657)^((5657-1)/2) ≠ 1 :=
      @power_ne_one 5657 3 ((5657-1)/2) [false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 5657)^((5657-1)/7) ≠ 1 :=
      @power_ne_one 5657 3 ((5657-1)/7) [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 5657)^((5657-1)/101) ≠ 1 :=
      @power_ne_one 5657 3 ((5657-1)/101) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime101,h101,True.intro⟩

theorem prime5711 : Nat.Prime 5711 := by
  apply prime_of_checked 5711 19 [2,5,571] (by decide +kernel)
  · exact @power_one 5711 19 (5711-1) [false,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 5711)^((5711-1)/2) ≠ 1 :=
      @power_ne_one 5711 19 ((5711-1)/2) [true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 5711)^((5711-1)/5) ≠ 1 :=
      @power_ne_one 5711 19 ((5711-1)/5) [false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (19 : ZMod 5711)^((5711-1)/571) ≠ 1 :=
      @power_ne_one 5711 19 ((5711-1)/571) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime571,h571,True.intro⟩

theorem prime6679 : Nat.Prime 6679 := by
  apply prime_of_checked 6679 7 [2,3,3,7,53] (by decide +kernel)
  · exact @power_one 6679 7 (6679-1) [false,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 6679)^((6679-1)/2) ≠ 1 :=
      @power_ne_one 6679 7 ((6679-1)/2) [true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 6679)^((6679-1)/3) ≠ 1 :=
      @power_ne_one 6679 7 ((6679-1)/3) [false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 6679)^((6679-1)/7) ≠ 1 :=
      @power_ne_one 6679 7 ((6679-1)/7) [false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (7 : ZMod 6679)^((6679-1)/53) ≠ 1 :=
      @power_ne_one 6679 7 ((6679-1)/53) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime53,h53,True.intro⟩

theorem prime6709 : Nat.Prime 6709 := by
  apply prime_of_checked 6709 2 [2,2,3,13,43] (by decide +kernel)
  · exact @power_one 6709 2 (6709-1) [false,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6709)^((6709-1)/2) ≠ 1 :=
      @power_ne_one 6709 2 ((6709-1)/2) [false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6709)^((6709-1)/3) ≠ 1 :=
      @power_ne_one 6709 2 ((6709-1)/3) [false,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 6709)^((6709-1)/13) ≠ 1 :=
      @power_ne_one 6709 2 ((6709-1)/13) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 6709)^((6709-1)/43) ≠ 1 :=
      @power_ne_one 6709 2 ((6709-1)/43) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime43,h43,True.intro⟩

theorem prime6761 : Nat.Prime 6761 := by
  apply prime_of_checked 6761 3 [2,2,2,5,13,13] (by decide +kernel)
  · exact @power_one 6761 3 (6761-1) [false,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6761)^((6761-1)/2) ≠ 1 :=
      @power_ne_one 6761 3 ((6761-1)/2) [false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 6761)^((6761-1)/5) ≠ 1 :=
      @power_ne_one 6761 3 ((6761-1)/5) [false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 6761)^((6761-1)/13) ≠ 1 :=
      @power_ne_one 6761 3 ((6761-1)/13) [false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime13,h13,prime13,h13,True.intro⟩

theorem prime6793 : Nat.Prime 6793 := by
  apply prime_of_checked 6793 10 [2,2,2,3,283] (by decide +kernel)
  · exact @power_one 6793 10 (6793-1) [false,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 6793)^((6793-1)/2) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/2) [false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 6793)^((6793-1)/3) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/3) [false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (10 : ZMod 6793)^((6793-1)/283) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/283) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime283,h283,True.intro⟩

theorem prime7187 : Nat.Prime 7187 := by
  apply prime_of_checked 7187 2 [2,3593] (by decide +kernel)
  · exact @power_one 7187 2 (7187-1) [false,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7187)^((7187-1)/2) ≠ 1 :=
      @power_ne_one 7187 2 ((7187-1)/2) [true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3593 : (2 : ZMod 7187)^((7187-1)/3593) ≠ 1 :=
      @power_ne_one 7187 2 ((7187-1)/3593) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3593,h3593,True.intro⟩

theorem prime7193 : Nat.Prime 7193 := by
  apply prime_of_checked 7193 3 [2,2,2,29,31] (by decide +kernel)
  · exact @power_one 7193 3 (7193-1) [false,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7193)^((7193-1)/2) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/2) [false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 7193)^((7193-1)/29) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/29) [false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 7193)^((7193-1)/31) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/31) [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime31,h31,True.intro⟩

theorem prime7297 : Nat.Prime 7297 := by
  apply prime_of_checked 7297 5 [2,2,2,2,2,2,2,3,19] (by decide +kernel)
  · exact @power_one 7297 5 (7297-1) [false,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7297)^((7297-1)/2) ≠ 1 :=
      @power_ne_one 7297 5 ((7297-1)/2) [false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7297)^((7297-1)/3) ≠ 1 :=
      @power_ne_one 7297 5 ((7297-1)/3) [false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 7297)^((7297-1)/19) ≠ 1 :=
      @power_ne_one 7297 5 ((7297-1)/19) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime19,h19,True.intro⟩

end A154258.ThreePrime649529
