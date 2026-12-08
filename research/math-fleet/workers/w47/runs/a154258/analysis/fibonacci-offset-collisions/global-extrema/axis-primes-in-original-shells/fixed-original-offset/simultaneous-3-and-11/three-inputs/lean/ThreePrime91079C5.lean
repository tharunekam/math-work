import Mathlib
import ThreePrime91079C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime30089 : Nat.Prime 30089 := by
  apply prime_of_checked 30089 3 [2,2,2,3761] (by decide +kernel)
  · exact @power_one 30089 3 (30089-1) [false,false,false,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30089)^((30089-1)/2) ≠ 1 :=
      @power_ne_one 30089 3 ((30089-1)/2) [false,false,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3761 : (3 : ZMod 30089)^((30089-1)/3761) ≠ 1 :=
      @power_ne_one 30089 3 ((30089-1)/3761) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3761,h3761,True.intro⟩

theorem prime30689 : Nat.Prime 30689 := by
  apply prime_of_checked 30689 3 [2,2,2,2,2,7,137] (by decide +kernel)
  · exact @power_one 30689 3 (30689-1) [false,false,false,false,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30689)^((30689-1)/2) ≠ 1 :=
      @power_ne_one 30689 3 ((30689-1)/2) [false,false,false,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 30689)^((30689-1)/7) ≠ 1 :=
      @power_ne_one 30689 3 ((30689-1)/7) [false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 30689)^((30689-1)/137) ≠ 1 :=
      @power_ne_one 30689 3 ((30689-1)/137) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime137,h137,True.intro⟩

theorem prime32083 : Nat.Prime 32083 := by
  apply prime_of_checked 32083 2 [2,3,5347] (by decide +kernel)
  · exact @power_one 32083 2 (32083-1) [false,true,false,false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 32083)^((32083-1)/2) ≠ 1 :=
      @power_ne_one 32083 2 ((32083-1)/2) [true,false,false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 32083)^((32083-1)/3) ≠ 1 :=
      @power_ne_one 32083 2 ((32083-1)/3) [false,true,true,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5347 : (2 : ZMod 32083)^((32083-1)/5347) ≠ 1 :=
      @power_ne_one 32083 2 ((32083-1)/5347) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5347,h5347,True.intro⟩

theorem prime32533 : Nat.Prime 32533 := by
  apply prime_of_checked 32533 2 [2,2,3,2711] (by decide +kernel)
  · exact @power_one 32533 2 (32533-1) [false,false,true,false,true,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 32533)^((32533-1)/2) ≠ 1 :=
      @power_ne_one 32533 2 ((32533-1)/2) [false,true,false,true,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 32533)^((32533-1)/3) ≠ 1 :=
      @power_ne_one 32533 2 ((32533-1)/3) [false,false,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2711 : (2 : ZMod 32533)^((32533-1)/2711) ≠ 1 :=
      @power_ne_one 32533 2 ((32533-1)/2711) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime2711,h2711,True.intro⟩

theorem prime33599 : Nat.Prime 33599 := by
  apply prime_of_checked 33599 11 [2,107,157] (by decide +kernel)
  · exact @power_one 33599 11 (33599-1) [false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 33599)^((33599-1)/2) ≠ 1 :=
      @power_ne_one 33599 11 ((33599-1)/2) [true,true,true,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 33599)^((33599-1)/107) ≠ 1 :=
      @power_ne_one 33599 11 ((33599-1)/107) [false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (11 : ZMod 33599)^((33599-1)/157) ≠ 1 :=
      @power_ne_one 33599 11 ((33599-1)/157) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime107,h107,prime157,h157,True.intro⟩

theorem prime33721 : Nat.Prime 33721 := by
  apply prime_of_checked 33721 11 [2,2,2,3,5,281] (by decide +kernel)
  · exact @power_one 33721 11 (33721-1) [false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 33721)^((33721-1)/2) ≠ 1 :=
      @power_ne_one 33721 11 ((33721-1)/2) [false,false,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 33721)^((33721-1)/3) ≠ 1 :=
      @power_ne_one 33721 11 ((33721-1)/3) [false,false,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 33721)^((33721-1)/5) ≠ 1 :=
      @power_ne_one 33721 11 ((33721-1)/5) [false,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (11 : ZMod 33721)^((33721-1)/281) ≠ 1 :=
      @power_ne_one 33721 11 ((33721-1)/281) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime281,h281,True.intro⟩

theorem prime34679 : Nat.Prime 34679 := by
  apply prime_of_checked 34679 7 [2,7,2477] (by decide +kernel)
  · exact @power_one 34679 7 (34679-1) [false,true,true,false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 34679)^((34679-1)/2) ≠ 1 :=
      @power_ne_one 34679 7 ((34679-1)/2) [true,true,false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 34679)^((34679-1)/7) ≠ 1 :=
      @power_ne_one 34679 7 ((34679-1)/7) [false,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2477 : (7 : ZMod 34679)^((34679-1)/2477) ≠ 1 :=
      @power_ne_one 34679 7 ((34679-1)/2477) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime2477,h2477,True.intro⟩

theorem prime35569 : Nat.Prime 35569 := by
  apply prime_of_checked 35569 11 [2,2,2,2,3,3,13,19] (by decide +kernel)
  · exact @power_one 35569 11 (35569-1) [false,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 35569)^((35569-1)/2) ≠ 1 :=
      @power_ne_one 35569 11 ((35569-1)/2) [false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 35569)^((35569-1)/3) ≠ 1 :=
      @power_ne_one 35569 11 ((35569-1)/3) [false,false,false,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 35569)^((35569-1)/13) ≠ 1 :=
      @power_ne_one 35569 11 ((35569-1)/13) [false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 35569)^((35569-1)/19) ≠ 1 :=
      @power_ne_one 35569 11 ((35569-1)/19) [false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime19,h19,True.intro⟩

theorem prime35993 : Nat.Prime 35993 := by
  apply prime_of_checked 35993 3 [2,2,2,11,409] (by decide +kernel)
  · exact @power_one 35993 3 (35993-1) [false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 35993)^((35993-1)/2) ≠ 1 :=
      @power_ne_one 35993 3 ((35993-1)/2) [false,false,true,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 35993)^((35993-1)/11) ≠ 1 :=
      @power_ne_one 35993 3 ((35993-1)/11) [false,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (3 : ZMod 35993)^((35993-1)/409) ≠ 1 :=
      @power_ne_one 35993 3 ((35993-1)/409) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime409,h409,True.intro⟩

theorem prime38273 : Nat.Prime 38273 := by
  apply prime_of_checked 38273 3 [2,2,2,2,2,2,2,13,23] (by decide +kernel)
  · exact @power_one 38273 3 (38273-1) [false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 38273)^((38273-1)/2) ≠ 1 :=
      @power_ne_one 38273 3 ((38273-1)/2) [false,false,false,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 38273)^((38273-1)/13) ≠ 1 :=
      @power_ne_one 38273 3 ((38273-1)/13) [false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 38273)^((38273-1)/23) ≠ 1 :=
      @power_ne_one 38273 3 ((38273-1)/23) [false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime23,h23,True.intro⟩

theorem prime44059 : Nat.Prime 44059 := by
  apply prime_of_checked 44059 2 [2,3,7,1049] (by decide +kernel)
  · exact @power_one 44059 2 (44059-1) [false,true,false,true,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 44059)^((44059-1)/2) ≠ 1 :=
      @power_ne_one 44059 2 ((44059-1)/2) [true,false,true,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 44059)^((44059-1)/3) ≠ 1 :=
      @power_ne_one 44059 2 ((44059-1)/3) [false,true,true,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 44059)^((44059-1)/7) ≠ 1 :=
      @power_ne_one 44059 2 ((44059-1)/7) [false,true,true,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (2 : ZMod 44059)^((44059-1)/1049) ≠ 1 :=
      @power_ne_one 44059 2 ((44059-1)/1049) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime1049,h1049,True.intro⟩

theorem prime45949 : Nat.Prime 45949 := by
  apply prime_of_checked 45949 2 [2,2,3,7,547] (by decide +kernel)
  · exact @power_one 45949 2 (45949-1) [false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45949)^((45949-1)/2) ≠ 1 :=
      @power_ne_one 45949 2 ((45949-1)/2) [false,true,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 45949)^((45949-1)/3) ≠ 1 :=
      @power_ne_one 45949 2 ((45949-1)/3) [false,false,true,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 45949)^((45949-1)/7) ≠ 1 :=
      @power_ne_one 45949 2 ((45949-1)/7) [false,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h547 : (2 : ZMod 45949)^((45949-1)/547) ≠ 1 :=
      @power_ne_one 45949 2 ((45949-1)/547) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime547,h547,True.intro⟩

theorem prime49547 : Nat.Prime 49547 := by
  apply prime_of_checked 49547 2 [2,7,3539] (by decide +kernel)
  · exact @power_one 49547 2 (49547-1) [false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 49547)^((49547-1)/2) ≠ 1 :=
      @power_ne_one 49547 2 ((49547-1)/2) [true,false,true,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 49547)^((49547-1)/7) ≠ 1 :=
      @power_ne_one 49547 2 ((49547-1)/7) [false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3539 : (2 : ZMod 49547)^((49547-1)/3539) ≠ 1 :=
      @power_ne_one 49547 2 ((49547-1)/3539) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime3539,h3539,True.intro⟩

theorem prime51197 : Nat.Prime 51197 := by
  apply prime_of_checked 51197 2 [2,2,12799] (by decide +kernel)
  · exact @power_one 51197 2 (51197-1) [false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 51197)^((51197-1)/2) ≠ 1 :=
      @power_ne_one 51197 2 ((51197-1)/2) [false,true,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12799 : (2 : ZMod 51197)^((51197-1)/12799) ≠ 1 :=
      @power_ne_one 51197 2 ((51197-1)/12799) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime12799,h12799,True.intro⟩

theorem prime51913 : Nat.Prime 51913 := by
  apply prime_of_checked 51913 10 [2,2,2,3,3,7,103] (by decide +kernel)
  · exact @power_one 51913 10 (51913-1) [false,false,false,true,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 51913)^((51913-1)/2) ≠ 1 :=
      @power_ne_one 51913 10 ((51913-1)/2) [false,false,true,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 51913)^((51913-1)/3) ≠ 1 :=
      @power_ne_one 51913 10 ((51913-1)/3) [false,false,false,true,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 51913)^((51913-1)/7) ≠ 1 :=
      @power_ne_one 51913 10 ((51913-1)/7) [false,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (10 : ZMod 51913)^((51913-1)/103) ≠ 1 :=
      @power_ne_one 51913 10 ((51913-1)/103) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime103,h103,True.intro⟩

theorem prime61553 : Nat.Prime 61553 := by
  apply prime_of_checked 61553 3 [2,2,2,2,3847] (by decide +kernel)
  · exact @power_one 61553 3 (61553-1) [false,false,false,false,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 61553)^((61553-1)/2) ≠ 1 :=
      @power_ne_one 61553 3 ((61553-1)/2) [false,false,false,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3847 : (3 : ZMod 61553)^((61553-1)/3847) ≠ 1 :=
      @power_ne_one 61553 3 ((61553-1)/3847) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3847,h3847,True.intro⟩

theorem prime66553 : Nat.Prime 66553 := by
  apply prime_of_checked 66553 10 [2,2,2,3,47,59] (by decide +kernel)
  · exact @power_one 66553 10 (66553-1) [false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 66553)^((66553-1)/2) ≠ 1 :=
      @power_ne_one 66553 10 ((66553-1)/2) [false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 66553)^((66553-1)/3) ≠ 1 :=
      @power_ne_one 66553 10 ((66553-1)/3) [false,false,false,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (10 : ZMod 66553)^((66553-1)/47) ≠ 1 :=
      @power_ne_one 66553 10 ((66553-1)/47) [false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (10 : ZMod 66553)^((66553-1)/59) ≠ 1 :=
      @power_ne_one 66553 10 ((66553-1)/59) [false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime47,h47,prime59,h59,True.intro⟩

theorem prime68927 : Nat.Prime 68927 := by
  apply prime_of_checked 68927 5 [2,11,13,241] (by decide +kernel)
  · exact @power_one 68927 5 (68927-1) [false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 68927)^((68927-1)/2) ≠ 1 :=
      @power_ne_one 68927 5 ((68927-1)/2) [true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 68927)^((68927-1)/11) ≠ 1 :=
      @power_ne_one 68927 5 ((68927-1)/11) [false,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 68927)^((68927-1)/13) ≠ 1 :=
      @power_ne_one 68927 5 ((68927-1)/13) [false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (5 : ZMod 68927)^((68927-1)/241) ≠ 1 :=
      @power_ne_one 68927 5 ((68927-1)/241) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime13,h13,prime241,h241,True.intro⟩

theorem prime70901 : Nat.Prime 70901 := by
  apply prime_of_checked 70901 2 [2,2,5,5,709] (by decide +kernel)
  · exact @power_one 70901 2 (70901-1) [false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 70901)^((70901-1)/2) ≠ 1 :=
      @power_ne_one 70901 2 ((70901-1)/2) [false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 70901)^((70901-1)/5) ≠ 1 :=
      @power_ne_one 70901 2 ((70901-1)/5) [false,false,true,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h709 : (2 : ZMod 70901)^((70901-1)/709) ≠ 1 :=
      @power_ne_one 70901 2 ((70901-1)/709) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime709,h709,True.intro⟩

theorem prime71809 : Nat.Prime 71809 := by
  apply prime_of_checked 71809 7 [2,2,2,2,2,2,2,3,11,17] (by decide +kernel)
  · exact @power_one 71809 7 (71809-1) [false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 71809)^((71809-1)/2) ≠ 1 :=
      @power_ne_one 71809 7 ((71809-1)/2) [false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 71809)^((71809-1)/3) ≠ 1 :=
      @power_ne_one 71809 7 ((71809-1)/3) [false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 71809)^((71809-1)/11) ≠ 1 :=
      @power_ne_one 71809 7 ((71809-1)/11) [false,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 71809)^((71809-1)/17) ≠ 1 :=
      @power_ne_one 71809 7 ((71809-1)/17) [false,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime17,h17,True.intro⟩

theorem prime75391 : Nat.Prime 75391 := by
  apply prime_of_checked 75391 3 [2,3,5,7,359] (by decide +kernel)
  · exact @power_one 75391 3 (75391-1) [false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 75391)^((75391-1)/2) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/2) [true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 75391)^((75391-1)/3) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/3) [false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 75391)^((75391-1)/5) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/5) [false,true,true,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 75391)^((75391-1)/7) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/7) [false,true,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (3 : ZMod 75391)^((75391-1)/359) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/359) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime359,h359,True.intro⟩

theorem prime84991 : Nat.Prime 84991 := by
  apply prime_of_checked 84991 3 [2,3,5,2833] (by decide +kernel)
  · exact @power_one 84991 3 (84991-1) [false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 84991)^((84991-1)/2) ≠ 1 :=
      @power_ne_one 84991 3 ((84991-1)/2) [true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 84991)^((84991-1)/3) ≠ 1 :=
      @power_ne_one 84991 3 ((84991-1)/3) [false,true,false,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 84991)^((84991-1)/5) ≠ 1 :=
      @power_ne_one 84991 3 ((84991-1)/5) [false,true,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2833 : (3 : ZMod 84991)^((84991-1)/2833) ≠ 1 :=
      @power_ne_one 84991 3 ((84991-1)/2833) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime2833,h2833,True.intro⟩

theorem prime85037 : Nat.Prime 85037 := by
  apply prime_of_checked 85037 2 [2,2,7,3037] (by decide +kernel)
  · exact @power_one 85037 2 (85037-1) [false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 85037)^((85037-1)/2) ≠ 1 :=
      @power_ne_one 85037 2 ((85037-1)/2) [false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 85037)^((85037-1)/7) ≠ 1 :=
      @power_ne_one 85037 2 ((85037-1)/7) [false,false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3037 : (2 : ZMod 85037)^((85037-1)/3037) ≠ 1 :=
      @power_ne_one 85037 2 ((85037-1)/3037) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime3037,h3037,True.intro⟩

theorem prime87427 : Nat.Prime 87427 := by
  apply prime_of_checked 87427 2 [2,3,3,3,1619] (by decide +kernel)
  · exact @power_one 87427 2 (87427-1) [false,true,false,false,false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 87427)^((87427-1)/2) ≠ 1 :=
      @power_ne_one 87427 2 ((87427-1)/2) [true,false,false,false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 87427)^((87427-1)/3) ≠ 1 :=
      @power_ne_one 87427 2 ((87427-1)/3) [false,true,true,false,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1619 : (2 : ZMod 87427)^((87427-1)/1619) ≠ 1 :=
      @power_ne_one 87427 2 ((87427-1)/1619) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime1619,h1619,True.intro⟩

theorem prime91079 : Nat.Prime 91079 := by
  apply prime_of_checked 91079 7 [2,13,31,113] (by decide +kernel)
  · exact @power_one 91079 7 (91079-1) [false,true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 91079)^((91079-1)/2) ≠ 1 :=
      @power_ne_one 91079 7 ((91079-1)/2) [true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 91079)^((91079-1)/13) ≠ 1 :=
      @power_ne_one 91079 7 ((91079-1)/13) [false,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 91079)^((91079-1)/31) ≠ 1 :=
      @power_ne_one 91079 7 ((91079-1)/31) [false,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (7 : ZMod 91079)^((91079-1)/113) ≠ 1 :=
      @power_ne_one 91079 7 ((91079-1)/113) [false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime31,h31,prime113,h113,True.intro⟩

theorem prime93229 : Nat.Prime 93229 := by
  apply prime_of_checked 93229 6 [2,2,3,17,457] (by decide +kernel)
  · exact @power_one 93229 6 (93229-1) [false,false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 93229)^((93229-1)/2) ≠ 1 :=
      @power_ne_one 93229 6 ((93229-1)/2) [false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 93229)^((93229-1)/3) ≠ 1 :=
      @power_ne_one 93229 6 ((93229-1)/3) [false,false,true,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 93229)^((93229-1)/17) ≠ 1 :=
      @power_ne_one 93229 6 ((93229-1)/17) [false,false,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h457 : (6 : ZMod 93229)^((93229-1)/457) ≠ 1 :=
      @power_ne_one 93229 6 ((93229-1)/457) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime457,h457,True.intro⟩

theorem prime115979 : Nat.Prime 115979 := by
  apply prime_of_checked 115979 2 [2,103,563] (by decide +kernel)
  · exact @power_one 115979 2 (115979-1) [false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 115979)^((115979-1)/2) ≠ 1 :=
      @power_ne_one 115979 2 ((115979-1)/2) [true,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 115979)^((115979-1)/103) ≠ 1 :=
      @power_ne_one 115979 2 ((115979-1)/103) [false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (2 : ZMod 115979)^((115979-1)/563) ≠ 1 :=
      @power_ne_one 115979 2 ((115979-1)/563) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime103,h103,prime563,h563,True.intro⟩

theorem prime126067 : Nat.Prime 126067 := by
  apply prime_of_checked 126067 3 [2,3,21011] (by decide +kernel)
  · exact @power_one 126067 3 (126067-1) [false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 126067)^((126067-1)/2) ≠ 1 :=
      @power_ne_one 126067 3 ((126067-1)/2) [true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 126067)^((126067-1)/3) ≠ 1 :=
      @power_ne_one 126067 3 ((126067-1)/3) [false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21011 : (3 : ZMod 126067)^((126067-1)/21011) ≠ 1 :=
      @power_ne_one 126067 3 ((126067-1)/21011) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime21011,h21011,True.intro⟩

theorem prime139439 : Nat.Prime 139439 := by
  apply prime_of_checked 139439 11 [2,13,31,173] (by decide +kernel)
  · exact @power_one 139439 11 (139439-1) [false,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 139439)^((139439-1)/2) ≠ 1 :=
      @power_ne_one 139439 11 ((139439-1)/2) [true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 139439)^((139439-1)/13) ≠ 1 :=
      @power_ne_one 139439 11 ((139439-1)/13) [false,true,true,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (11 : ZMod 139439)^((139439-1)/31) ≠ 1 :=
      @power_ne_one 139439 11 ((139439-1)/31) [false,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (11 : ZMod 139439)^((139439-1)/173) ≠ 1 :=
      @power_ne_one 139439 11 ((139439-1)/173) [false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime31,h31,prime173,h173,True.intro⟩

theorem prime152267 : Nat.Prime 152267 := by
  apply prime_of_checked 152267 2 [2,19,4007] (by decide +kernel)
  · exact @power_one 152267 2 (152267-1) [false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 152267)^((152267-1)/2) ≠ 1 :=
      @power_ne_one 152267 2 ((152267-1)/2) [true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 152267)^((152267-1)/19) ≠ 1 :=
      @power_ne_one 152267 2 ((152267-1)/19) [false,true,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4007 : (2 : ZMod 152267)^((152267-1)/4007) ≠ 1 :=
      @power_ne_one 152267 2 ((152267-1)/4007) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime4007,h4007,True.intro⟩

theorem prime159023 : Nat.Prime 159023 := by
  apply prime_of_checked 159023 5 [2,23,3457] (by decide +kernel)
  · exact @power_one 159023 5 (159023-1) [false,true,true,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 159023)^((159023-1)/2) ≠ 1 :=
      @power_ne_one 159023 5 ((159023-1)/2) [true,true,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 159023)^((159023-1)/23) ≠ 1 :=
      @power_ne_one 159023 5 ((159023-1)/23) [false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3457 : (5 : ZMod 159023)^((159023-1)/3457) ≠ 1 :=
      @power_ne_one 159023 5 ((159023-1)/3457) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime3457,h3457,True.intro⟩

theorem prime160163 : Nat.Prime 160163 := by
  apply prime_of_checked 160163 2 [2,73,1097] (by decide +kernel)
  · exact @power_one 160163 2 (160163-1) [false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 160163)^((160163-1)/2) ≠ 1 :=
      @power_ne_one 160163 2 ((160163-1)/2) [true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 160163)^((160163-1)/73) ≠ 1 :=
      @power_ne_one 160163 2 ((160163-1)/73) [false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1097 : (2 : ZMod 160163)^((160163-1)/1097) ≠ 1 :=
      @power_ne_one 160163 2 ((160163-1)/1097) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime73,h73,prime1097,h1097,True.intro⟩

theorem prime163337 : Nat.Prime 163337 := by
  apply prime_of_checked 163337 3 [2,2,2,17,1201] (by decide +kernel)
  · exact @power_one 163337 3 (163337-1) [false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 163337)^((163337-1)/2) ≠ 1 :=
      @power_ne_one 163337 3 ((163337-1)/2) [false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 163337)^((163337-1)/17) ≠ 1 :=
      @power_ne_one 163337 3 ((163337-1)/17) [false,false,false,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1201 : (3 : ZMod 163337)^((163337-1)/1201) ≠ 1 :=
      @power_ne_one 163337 3 ((163337-1)/1201) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime1201,h1201,True.intro⟩

theorem prime164587 : Nat.Prime 164587 := by
  apply prime_of_checked 164587 2 [2,3,27431] (by decide +kernel)
  · exact @power_one 164587 2 (164587-1) [false,true,false,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 164587)^((164587-1)/2) ≠ 1 :=
      @power_ne_one 164587 2 ((164587-1)/2) [true,false,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 164587)^((164587-1)/3) ≠ 1 :=
      @power_ne_one 164587 2 ((164587-1)/3) [false,true,true,true,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h27431 : (2 : ZMod 164587)^((164587-1)/27431) ≠ 1 :=
      @power_ne_one 164587 2 ((164587-1)/27431) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime27431,h27431,True.intro⟩

theorem prime191551 : Nat.Prime 191551 := by
  apply prime_of_checked 191551 3 [2,3,5,5,1277] (by decide +kernel)
  · exact @power_one 191551 3 (191551-1) [false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 191551)^((191551-1)/2) ≠ 1 :=
      @power_ne_one 191551 3 ((191551-1)/2) [true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 191551)^((191551-1)/3) ≠ 1 :=
      @power_ne_one 191551 3 ((191551-1)/3) [false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 191551)^((191551-1)/5) ≠ 1 :=
      @power_ne_one 191551 3 ((191551-1)/5) [false,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1277 : (3 : ZMod 191551)^((191551-1)/1277) ≠ 1 :=
      @power_ne_one 191551 3 ((191551-1)/1277) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime1277,h1277,True.intro⟩

theorem prime196499 : Nat.Prime 196499 := by
  apply prime_of_checked 196499 2 [2,19,5171] (by decide +kernel)
  · exact @power_one 196499 2 (196499-1) [false,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 196499)^((196499-1)/2) ≠ 1 :=
      @power_ne_one 196499 2 ((196499-1)/2) [true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 196499)^((196499-1)/19) ≠ 1 :=
      @power_ne_one 196499 2 ((196499-1)/19) [false,true,true,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5171 : (2 : ZMod 196499)^((196499-1)/5171) ≠ 1 :=
      @power_ne_one 196499 2 ((196499-1)/5171) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime5171,h5171,True.intro⟩

theorem prime231431 : Nat.Prime 231431 := by
  apply prime_of_checked 231431 7 [2,5,23143] (by decide +kernel)
  · exact @power_one 231431 7 (231431-1) [false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 231431)^((231431-1)/2) ≠ 1 :=
      @power_ne_one 231431 7 ((231431-1)/2) [true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 231431)^((231431-1)/5) ≠ 1 :=
      @power_ne_one 231431 7 ((231431-1)/5) [false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23143 : (7 : ZMod 231431)^((231431-1)/23143) ≠ 1 :=
      @power_ne_one 231431 7 ((231431-1)/23143) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime23143,h23143,True.intro⟩

theorem prime278879 : Nat.Prime 278879 := by
  apply prime_of_checked 278879 17 [2,139439] (by decide +kernel)
  · exact @power_one 278879 17 (278879-1) [false,true,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 278879)^((278879-1)/2) ≠ 1 :=
      @power_ne_one 278879 17 ((278879-1)/2) [true,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139439 : (17 : ZMod 278879)^((278879-1)/139439) ≠ 1 :=
      @power_ne_one 278879 17 ((278879-1)/139439) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime139439,h139439,True.intro⟩

theorem prime300823 : Nat.Prime 300823 := by
  apply prime_of_checked 300823 3 [2,3,181,277] (by decide +kernel)
  · exact @power_one 300823 3 (300823-1) [false,true,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 300823)^((300823-1)/2) ≠ 1 :=
      @power_ne_one 300823 3 ((300823-1)/2) [true,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 300823)^((300823-1)/3) ≠ 1 :=
      @power_ne_one 300823 3 ((300823-1)/3) [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 300823)^((300823-1)/181) ≠ 1 :=
      @power_ne_one 300823 3 ((300823-1)/181) [false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h277 : (3 : ZMod 300823)^((300823-1)/277) ≠ 1 :=
      @power_ne_one 300823 3 ((300823-1)/277) [false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime181,h181,prime277,h277,True.intro⟩

theorem prime311293 : Nat.Prime 311293 := by
  apply prime_of_checked 311293 5 [2,2,3,3,8647] (by decide +kernel)
  · exact @power_one 311293 5 (311293-1) [false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 311293)^((311293-1)/2) ≠ 1 :=
      @power_ne_one 311293 5 ((311293-1)/2) [false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 311293)^((311293-1)/3) ≠ 1 :=
      @power_ne_one 311293 5 ((311293-1)/3) [false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8647 : (5 : ZMod 311293)^((311293-1)/8647) ≠ 1 :=
      @power_ne_one 311293 5 ((311293-1)/8647) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime8647,h8647,True.intro⟩

end A154258.ThreePrime91079
