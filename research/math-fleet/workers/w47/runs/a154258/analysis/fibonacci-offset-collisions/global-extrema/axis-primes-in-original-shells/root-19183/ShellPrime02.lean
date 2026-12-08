import Mathlib
import KernelPratt
import ShellPrime01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem prime9619 : Nat.Prime 9619 := by
  apply A154258.KernelPratt.prime_of_checked 9619 2 [2,3,7,229] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 9619 2 (9619-1) [false,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9619) ^ ((9619-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9619 2 ((9619-1)/2) [true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 9619) ^ ((9619-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9619 2 ((9619-1)/3) [false,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 9619) ^ ((9619-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9619 2 ((9619-1)/7) [false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 9619) ^ ((9619-1)/229) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9619 2 ((9619-1)/229) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime229,h229,True.intro⟩

theorem prime10531 : Nat.Prime 10531 := by
  apply A154258.KernelPratt.prime_of_checked 10531 3 [2,3,3,3,3,5,13] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 10531 3 (10531-1) [false,true,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10531) ^ ((10531-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10531 3 ((10531-1)/2) [true,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10531) ^ ((10531-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10531 3 ((10531-1)/3) [false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 10531) ^ ((10531-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10531 3 ((10531-1)/5) [false,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 10531) ^ ((10531-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10531 3 ((10531-1)/13) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime13,h13,True.intro⟩

theorem prime12437 : Nat.Prime 12437 := by
  apply A154258.KernelPratt.prime_of_checked 12437 2 [2,2,3109] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12437 2 (12437-1) [false,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12437) ^ ((12437-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12437 2 ((12437-1)/2) [false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3109 : (2 : ZMod 12437) ^ ((12437-1)/3109) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12437 2 ((12437-1)/3109) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3109,h3109,True.intro⟩

theorem prime13177 : Nat.Prime 13177 := by
  apply A154258.KernelPratt.prime_of_checked 13177 5 [2,2,2,3,3,3,61] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 13177 5 (13177-1) [false,false,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13177) ^ ((13177-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13177 5 ((13177-1)/2) [false,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13177) ^ ((13177-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13177 5 ((13177-1)/3) [false,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 13177) ^ ((13177-1)/61) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13177 5 ((13177-1)/61) [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime61,h61,True.intro⟩

theorem prime14197 : Nat.Prime 14197 := by
  apply A154258.KernelPratt.prime_of_checked 14197 11 [2,2,3,7,13,13] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 14197 11 (14197-1) [false,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 14197) ^ ((14197-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14197 11 ((14197-1)/2) [false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 14197) ^ ((14197-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14197 11 ((14197-1)/3) [false,false,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 14197) ^ ((14197-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14197 11 ((14197-1)/7) [false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 14197) ^ ((14197-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14197 11 ((14197-1)/13) [false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime13,h13,prime13,h13,True.intro⟩

theorem prime18181 : Nat.Prime 18181 := by
  apply A154258.KernelPratt.prime_of_checked 18181 2 [2,2,3,3,5,101] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 18181 2 (18181-1) [false,false,true,false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 18181) ^ ((18181-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18181 2 ((18181-1)/2) [false,true,false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 18181) ^ ((18181-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18181 2 ((18181-1)/3) [false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 18181) ^ ((18181-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18181 2 ((18181-1)/5) [false,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 18181) ^ ((18181-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18181 2 ((18181-1)/101) [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime101,h101,True.intro⟩

theorem prime19183 : Nat.Prime 19183 := by
  apply A154258.KernelPratt.prime_of_checked 19183 3 [2,3,23,139] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 19183 3 (19183-1) [false,true,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 19183) ^ ((19183-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19183 3 ((19183-1)/2) [true,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 19183) ^ ((19183-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19183 3 ((19183-1)/3) [false,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 19183) ^ ((19183-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19183 3 ((19183-1)/23) [false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 19183) ^ ((19183-1)/139) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19183 3 ((19183-1)/139) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime139,h139,True.intro⟩

theorem prime21701 : Nat.Prime 21701 := by
  apply A154258.KernelPratt.prime_of_checked 21701 2 [2,2,5,5,7,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 21701 2 (21701-1) [false,false,true,false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21701) ^ ((21701-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 21701 2 ((21701-1)/2) [false,true,false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 21701) ^ ((21701-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 21701 2 ((21701-1)/5) [false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 21701) ^ ((21701-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 21701 2 ((21701-1)/7) [false,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 21701) ^ ((21701-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 21701 2 ((21701-1)/31) [false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime31,h31,True.intro⟩

theorem prime31723 : Nat.Prime 31723 := by
  apply A154258.KernelPratt.prime_of_checked 31723 3 [2,3,17,311] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 31723 3 (31723-1) [false,true,false,true,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 31723) ^ ((31723-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31723 3 ((31723-1)/2) [true,false,true,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 31723) ^ ((31723-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31723 3 ((31723-1)/3) [false,true,true,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 31723) ^ ((31723-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31723 3 ((31723-1)/17) [false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h311 : (3 : ZMod 31723) ^ ((31723-1)/311) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31723 3 ((31723-1)/311) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime311,h311,True.intro⟩

theorem prime42451 : Nat.Prime 42451 := by
  apply A154258.KernelPratt.prime_of_checked 42451 3 [2,3,5,5,283] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 42451 3 (42451-1) [false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 42451) ^ ((42451-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 42451 3 ((42451-1)/2) [true,false,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 42451) ^ ((42451-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 42451 3 ((42451-1)/3) [false,true,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 42451) ^ ((42451-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 42451 3 ((42451-1)/5) [false,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 42451) ^ ((42451-1)/283) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 42451 3 ((42451-1)/283) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime283,h283,True.intro⟩

theorem prime43457 : Nat.Prime 43457 := by
  apply A154258.KernelPratt.prime_of_checked 43457 3 [2,2,2,2,2,2,7,97] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 43457 3 (43457-1) [false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 43457) ^ ((43457-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 43457 3 ((43457-1)/2) [false,false,false,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 43457) ^ ((43457-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 43457 3 ((43457-1)/7) [false,false,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 43457) ^ ((43457-1)/97) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 43457 3 ((43457-1)/97) [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime97,h97,True.intro⟩

theorem prime51109 : Nat.Prime 51109 := by
  apply A154258.KernelPratt.prime_of_checked 51109 10 [2,2,3,4259] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 51109 10 (51109-1) [false,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 51109) ^ ((51109-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51109 10 ((51109-1)/2) [false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 51109) ^ ((51109-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51109 10 ((51109-1)/3) [false,false,true,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4259 : (10 : ZMod 51109) ^ ((51109-1)/4259) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51109 10 ((51109-1)/4259) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime4259,h4259,True.intro⟩

theorem prime66161 : Nat.Prime 66161 := by
  apply A154258.KernelPratt.prime_of_checked 66161 3 [2,2,2,2,5,827] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 66161 3 (66161-1) [false,false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 66161) ^ ((66161-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66161 3 ((66161-1)/2) [false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 66161) ^ ((66161-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66161 3 ((66161-1)/5) [false,false,false,false,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (3 : ZMod 66161) ^ ((66161-1)/827) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66161 3 ((66161-1)/827) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime827,h827,True.intro⟩

theorem prime107599 : Nat.Prime 107599 := by
  apply A154258.KernelPratt.prime_of_checked 107599 3 [2,3,79,227] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 107599 3 (107599-1) [false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107599) ^ ((107599-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107599 3 ((107599-1)/2) [true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107599) ^ ((107599-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107599 3 ((107599-1)/3) [false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 107599) ^ ((107599-1)/79) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107599 3 ((107599-1)/79) [false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (3 : ZMod 107599) ^ ((107599-1)/227) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107599 3 ((107599-1)/227) [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime79,h79,prime227,h227,True.intro⟩

theorem prime204437 : Nat.Prime 204437 := by
  apply A154258.KernelPratt.prime_of_checked 204437 2 [2,2,51109] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 204437 2 (204437-1) [false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 204437) ^ ((204437-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 204437 2 ((204437-1)/2) [false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h51109 : (2 : ZMod 204437) ^ ((204437-1)/51109) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 204437 2 ((204437-1)/51109) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime51109,h51109,True.intro⟩

theorem prime227153 : Nat.Prime 227153 := by
  apply A154258.KernelPratt.prime_of_checked 227153 3 [2,2,2,2,14197] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 227153 3 (227153-1) [false,false,false,false,true,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 227153) ^ ((227153-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227153 3 ((227153-1)/2) [false,false,false,true,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14197 : (3 : ZMod 227153) ^ ((227153-1)/14197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227153 3 ((227153-1)/14197) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime14197,h14197,True.intro⟩

theorem prime265513 : Nat.Prime 265513 := by
  apply A154258.KernelPratt.prime_of_checked 265513 5 [2,2,2,3,13,23,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 265513 5 (265513-1) [false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 265513) ^ ((265513-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265513 5 ((265513-1)/2) [false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 265513) ^ ((265513-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265513 5 ((265513-1)/3) [false,false,false,true,true,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 265513) ^ ((265513-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265513 5 ((265513-1)/13) [false,false,false,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 265513) ^ ((265513-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265513 5 ((265513-1)/23) [false,false,false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 265513) ^ ((265513-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265513 5 ((265513-1)/37) [false,false,false,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime23,h23,prime37,h37,True.intro⟩

theorem prime403063 : Nat.Prime 403063 := by
  apply A154258.KernelPratt.prime_of_checked 403063 3 [2,3,11,31,197] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 403063 3 (403063-1) [false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 403063) ^ ((403063-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 403063 3 ((403063-1)/2) [true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 403063) ^ ((403063-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 403063 3 ((403063-1)/3) [false,true,false,false,true,false,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 403063) ^ ((403063-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 403063 3 ((403063-1)/11) [false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 403063) ^ ((403063-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 403063 3 ((403063-1)/31) [false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (3 : ZMod 403063) ^ ((403063-1)/197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 403063 3 ((403063-1)/197) [false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime31,h31,prime197,h197,True.intro⟩

theorem prime565441 : Nat.Prime 565441 := by
  apply A154258.KernelPratt.prime_of_checked 565441 22 [2,2,2,2,2,2,3,5,19,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 565441 22 (565441-1) [false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (22 : ZMod 565441) ^ ((565441-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 565441 22 ((565441-1)/2) [false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 565441) ^ ((565441-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 565441 22 ((565441-1)/3) [false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 565441) ^ ((565441-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 565441 22 ((565441-1)/5) [false,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (22 : ZMod 565441) ^ ((565441-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 565441 22 ((565441-1)/19) [false,false,false,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (22 : ZMod 565441) ^ ((565441-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 565441 22 ((565441-1)/31) [false,false,false,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime19,h19,prime31,h31,True.intro⟩

theorem prime773081 : Nat.Prime 773081 := by
  apply A154258.KernelPratt.prime_of_checked 773081 6 [2,2,2,5,7,11,251] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 773081 6 (773081-1) [false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 773081) ^ ((773081-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 773081 6 ((773081-1)/2) [false,false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 773081) ^ ((773081-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 773081 6 ((773081-1)/5) [false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 773081) ^ ((773081-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 773081 6 ((773081-1)/7) [false,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 773081) ^ ((773081-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 773081 6 ((773081-1)/11) [false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (6 : ZMod 773081) ^ ((773081-1)/251) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 773081 6 ((773081-1)/251) [false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime11,h11,prime251,h251,True.intro⟩

theorem prime1268921 : Nat.Prime 1268921 := by
  apply A154258.KernelPratt.prime_of_checked 1268921 6 [2,2,2,5,31723] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1268921 6 (1268921-1) [false,false,false,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1268921) ^ ((1268921-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1268921 6 ((1268921-1)/2) [false,false,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1268921) ^ ((1268921-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1268921 6 ((1268921-1)/5) [false,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31723 : (6 : ZMod 1268921) ^ ((1268921-1)/31723) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1268921 6 ((1268921-1)/31723) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime31723,h31723,True.intro⟩

theorem prime1572607 : Nat.Prime 1572607 := by
  apply A154258.KernelPratt.prime_of_checked 1572607 3 [2,3,3,7,7,1783] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1572607 3 (1572607-1) [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1572607) ^ ((1572607-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1572607 3 ((1572607-1)/2) [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1572607) ^ ((1572607-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1572607 3 ((1572607-1)/3) [false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1572607) ^ ((1572607-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1572607 3 ((1572607-1)/7) [false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1783 : (3 : ZMod 1572607) ^ ((1572607-1)/1783) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1572607 3 ((1572607-1)/1783) [false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime1783,h1783,True.intro⟩

theorem prime2300131 : Nat.Prime 2300131 := by
  apply A154258.KernelPratt.prime_of_checked 2300131 3 [2,3,3,3,5,7,1217] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2300131 3 (2300131-1) [false,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2300131) ^ ((2300131-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2300131 3 ((2300131-1)/2) [true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2300131) ^ ((2300131-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2300131 3 ((2300131-1)/3) [false,true,true,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2300131) ^ ((2300131-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2300131 3 ((2300131-1)/5) [false,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2300131) ^ ((2300131-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2300131 3 ((2300131-1)/7) [false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1217 : (3 : ZMod 2300131) ^ ((2300131-1)/1217) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2300131 3 ((2300131-1)/1217) [false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime1217,h1217,True.intro⟩

theorem prime3345467 : Nat.Prime 3345467 := by
  apply A154258.KernelPratt.prime_of_checked 3345467 2 [2,37,53,853] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3345467 2 (3345467-1) [false,true,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3345467) ^ ((3345467-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3345467 2 ((3345467-1)/2) [true,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 3345467) ^ ((3345467-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3345467 2 ((3345467-1)/37) [false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 3345467) ^ ((3345467-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3345467 2 ((3345467-1)/53) [false,true,false,false,true,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (2 : ZMod 3345467) ^ ((3345467-1)/853) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3345467 2 ((3345467-1)/853) [false,true,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime37,h37,prime53,h53,prime853,h853,True.intro⟩

theorem prime3679867 : Nat.Prime 3679867 := by
  apply A154258.KernelPratt.prime_of_checked 3679867 3 [2,3,3,204437] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3679867 3 (3679867-1) [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3679867) ^ ((3679867-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3679867 3 ((3679867-1)/2) [true,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3679867) ^ ((3679867-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3679867 3 ((3679867-1)/3) [false,true,true,true,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h204437 : (3 : ZMod 3679867) ^ ((3679867-1)/204437) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3679867 3 ((3679867-1)/204437) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime204437,h204437,True.intro⟩

theorem prime3795457 : Nat.Prime 3795457 := by
  apply A154258.KernelPratt.prime_of_checked 3795457 5 [2,2,2,2,2,2,2,2,2,3,7,353] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3795457 5 (3795457-1) [false,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3795457) ^ ((3795457-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3795457 5 ((3795457-1)/2) [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3795457) ^ ((3795457-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3795457 5 ((3795457-1)/3) [false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3795457) ^ ((3795457-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3795457 5 ((3795457-1)/7) [false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h353 : (5 : ZMod 3795457) ^ ((3795457-1)/353) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3795457 5 ((3795457-1)/353) [false,false,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime353,h353,True.intro⟩

theorem prime4598329 : Nat.Prime 4598329 := by
  apply A154258.KernelPratt.prime_of_checked 4598329 13 [2,2,2,3,7,101,271] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 4598329 13 (4598329-1) [false,false,false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 4598329) ^ ((4598329-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4598329 13 ((4598329-1)/2) [false,false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 4598329) ^ ((4598329-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4598329 13 ((4598329-1)/3) [false,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 4598329) ^ ((4598329-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4598329 13 ((4598329-1)/7) [false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (13 : ZMod 4598329) ^ ((4598329-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4598329 13 ((4598329-1)/101) [false,false,false,true,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (13 : ZMod 4598329) ^ ((4598329-1)/271) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4598329 13 ((4598329-1)/271) [false,false,false,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime101,h101,prime271,h271,True.intro⟩

theorem prime7076833 : Nat.Prime 7076833 := by
  apply A154258.KernelPratt.prime_of_checked 7076833 5 [2,2,2,2,2,3,7,10531] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7076833 5 (7076833-1) [false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7076833) ^ ((7076833-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7076833 5 ((7076833-1)/2) [false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7076833) ^ ((7076833-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7076833 5 ((7076833-1)/3) [false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 7076833) ^ ((7076833-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7076833 5 ((7076833-1)/7) [false,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10531 : (5 : ZMod 7076833) ^ ((7076833-1)/10531) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7076833 5 ((7076833-1)/10531) [false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime10531,h10531,True.intro⟩

theorem prime7359917 : Nat.Prime 7359917 := by
  apply A154258.KernelPratt.prime_of_checked 7359917 2 [2,2,19,113,857] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7359917 2 (7359917-1) [false,false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7359917) ^ ((7359917-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7359917 2 ((7359917-1)/2) [false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 7359917) ^ ((7359917-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7359917 2 ((7359917-1)/19) [false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 7359917) ^ ((7359917-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7359917 2 ((7359917-1)/113) [false,false,true,true,false,true,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h857 : (2 : ZMod 7359917) ^ ((7359917-1)/857) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7359917 2 ((7359917-1)/857) [false,false,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime113,h113,prime857,h857,True.intro⟩

theorem prime12181271 : Nat.Prime 12181271 := by
  apply A154258.KernelPratt.prime_of_checked 12181271 7 [2,5,67,18181] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12181271 7 (12181271-1) [false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 12181271) ^ ((12181271-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12181271 7 ((12181271-1)/2) [true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 12181271) ^ ((12181271-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12181271 7 ((12181271-1)/5) [false,true,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 12181271) ^ ((12181271-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12181271 7 ((12181271-1)/67) [false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h18181 : (7 : ZMod 12181271) ^ ((12181271-1)/18181) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12181271 7 ((12181271-1)/18181) [false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime67,h67,prime18181,h18181,True.intro⟩

end A154258.TwelvePrimes
