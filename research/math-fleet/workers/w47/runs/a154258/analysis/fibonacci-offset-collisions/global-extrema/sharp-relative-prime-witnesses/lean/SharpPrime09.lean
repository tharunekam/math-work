import Mathlib
import SharpPrime08

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p35201 : Nat.Prime 35201 := by
  apply A154258.KernelPratt.prime_of_checked 35201 3 [2,2,2,2,2,2,2,5,5,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 35201 3 (35201-1) [false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 35201) ^ ((35201-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35201 3 ((35201-1)/2) [false,false,false,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 35201) ^ ((35201-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35201 3 ((35201-1)/5) [false,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 35201) ^ ((35201-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35201 3 ((35201-1)/11) [false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,p5,h5,p11,h11,True.intro⟩

theorem p39089 : Nat.Prime 39089 := by
  apply A154258.KernelPratt.prime_of_checked 39089 3 [2,2,2,2,7,349] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 39089 3 (39089-1) [false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 39089) ^ ((39089-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39089 3 ((39089-1)/2) [false,false,false,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 39089) ^ ((39089-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39089 3 ((39089-1)/7) [false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h349 : (3 : ZMod 39089) ^ ((39089-1)/349) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39089 3 ((39089-1)/349) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p7,h7,p349,h349,True.intro⟩

theorem p39791 : Nat.Prime 39791 := by
  apply A154258.KernelPratt.prime_of_checked 39791 11 [2,5,23,173] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 39791 11 (39791-1) [false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 39791) ^ ((39791-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39791 11 ((39791-1)/2) [true,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 39791) ^ ((39791-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39791 11 ((39791-1)/5) [false,true,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 39791) ^ ((39791-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39791 11 ((39791-1)/23) [false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (11 : ZMod 39791) ^ ((39791-1)/173) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 39791 11 ((39791-1)/173) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p23,h23,p173,h173,True.intro⟩

theorem p40933 : Nat.Prime 40933 := by
  apply A154258.KernelPratt.prime_of_checked 40933 2 [2,2,3,3,3,379] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 40933 2 (40933-1) [false,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 40933) ^ ((40933-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 40933 2 ((40933-1)/2) [false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 40933) ^ ((40933-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 40933 2 ((40933-1)/3) [false,false,true,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 40933) ^ ((40933-1)/379) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 40933 2 ((40933-1)/379) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p3,h3,p3,h3,p379,h379,True.intro⟩

theorem p45061 : Nat.Prime 45061 := by
  apply A154258.KernelPratt.prime_of_checked 45061 2 [2,2,3,5,751] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 45061 2 (45061-1) [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45061) ^ ((45061-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45061 2 ((45061-1)/2) [false,true,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 45061) ^ ((45061-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45061 2 ((45061-1)/3) [false,false,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 45061) ^ ((45061-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45061 2 ((45061-1)/5) [false,false,true,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (2 : ZMod 45061) ^ ((45061-1)/751) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45061 2 ((45061-1)/751) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p751,h751,True.intro⟩

theorem p53593 : Nat.Prime 53593 := by
  apply A154258.KernelPratt.prime_of_checked 53593 5 [2,2,2,3,7,11,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 53593 5 (53593-1) [false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 53593) ^ ((53593-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 53593 5 ((53593-1)/2) [false,false,true,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 53593) ^ ((53593-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 53593 5 ((53593-1)/3) [false,false,false,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 53593) ^ ((53593-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 53593 5 ((53593-1)/7) [false,false,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 53593) ^ ((53593-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 53593 5 ((53593-1)/11) [false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 53593) ^ ((53593-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 53593 5 ((53593-1)/29) [false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p7,h7,p11,h11,p29,h29,True.intro⟩

theorem p54269 : Nat.Prime 54269 := by
  apply A154258.KernelPratt.prime_of_checked 54269 2 [2,2,13567] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 54269 2 (54269-1) [false,false,true,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 54269) ^ ((54269-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 54269 2 ((54269-1)/2) [false,true,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13567 : (2 : ZMod 54269) ^ ((54269-1)/13567) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 54269 2 ((54269-1)/13567) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p13567,h13567,True.intro⟩

theorem p61153 : Nat.Prime 61153 := by
  apply A154258.KernelPratt.prime_of_checked 61153 10 [2,2,2,2,2,3,7,7,13] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 61153 10 (61153-1) [false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 61153) ^ ((61153-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 61153 10 ((61153-1)/2) [false,false,false,false,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 61153) ^ ((61153-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 61153 10 ((61153-1)/3) [false,false,false,false,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 61153) ^ ((61153-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 61153 10 ((61153-1)/7) [false,false,false,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 61153) ^ ((61153-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 61153 10 ((61153-1)/13) [false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p7,h7,p7,h7,p13,h13,True.intro⟩

theorem p63179 : Nat.Prime 63179 := by
  apply A154258.KernelPratt.prime_of_checked 63179 2 [2,31,1019] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 63179 2 (63179-1) [false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 63179) ^ ((63179-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 63179 2 ((63179-1)/2) [true,false,true,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 63179) ^ ((63179-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 63179 2 ((63179-1)/31) [false,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1019 : (2 : ZMod 63179) ^ ((63179-1)/1019) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 63179 2 ((63179-1)/1019) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p31,h31,p1019,h1019,True.intro⟩

theorem p73679 : Nat.Prime 73679 := by
  apply A154258.KernelPratt.prime_of_checked 73679 14 [2,11,17,197] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 73679 14 (73679-1) [false,true,true,true,false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 73679) ^ ((73679-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 73679 14 ((73679-1)/2) [true,true,true,false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (14 : ZMod 73679) ^ ((73679-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 73679 14 ((73679-1)/11) [false,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (14 : ZMod 73679) ^ ((73679-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 73679 14 ((73679-1)/17) [false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (14 : ZMod 73679) ^ ((73679-1)/197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 73679 14 ((73679-1)/197) [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p11,h11,p17,h17,p197,h197,True.intro⟩

theorem p74861 : Nat.Prime 74861 := by
  apply A154258.KernelPratt.prime_of_checked 74861 2 [2,2,5,19,197] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 74861 2 (74861-1) [false,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 74861) ^ ((74861-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 74861 2 ((74861-1)/2) [false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 74861) ^ ((74861-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 74861 2 ((74861-1)/5) [false,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 74861) ^ ((74861-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 74861 2 ((74861-1)/19) [false,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 74861) ^ ((74861-1)/197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 74861 2 ((74861-1)/197) [false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p19,h19,p197,h197,True.intro⟩

theorem p79601 : Nat.Prime 79601 := by
  apply A154258.KernelPratt.prime_of_checked 79601 3 [2,2,2,2,5,5,199] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 79601 3 (79601-1) [false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 79601) ^ ((79601-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 79601 3 ((79601-1)/2) [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 79601) ^ ((79601-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 79601 3 ((79601-1)/5) [false,false,false,false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 79601) ^ ((79601-1)/199) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 79601 3 ((79601-1)/199) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,p5,h5,p199,h199,True.intro⟩

theorem p85243 : Nat.Prime 85243 := by
  apply A154258.KernelPratt.prime_of_checked 85243 3 [2,3,14207] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 85243 3 (85243-1) [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 85243) ^ ((85243-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85243 3 ((85243-1)/2) [true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 85243) ^ ((85243-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85243 3 ((85243-1)/3) [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14207 : (3 : ZMod 85243) ^ ((85243-1)/14207) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85243 3 ((85243-1)/14207) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p14207,h14207,True.intro⟩

theorem p85751 : Nat.Prime 85751 := by
  apply A154258.KernelPratt.prime_of_checked 85751 14 [2,5,5,5,7,7,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 85751 14 (85751-1) [false,true,true,false,true,true,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 85751) ^ ((85751-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85751 14 ((85751-1)/2) [true,true,false,true,true,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 85751) ^ ((85751-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85751 14 ((85751-1)/5) [false,true,true,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 85751) ^ ((85751-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 85751 14 ((85751-1)/7) [false,true,false,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p5,h5,p5,h5,p7,h7,p7,h7,p7,h7,True.intro⟩

theorem p87853 : Nat.Prime 87853 := by
  apply A154258.KernelPratt.prime_of_checked 87853 2 [2,2,3,7321] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 87853 2 (87853-1) [false,false,true,true,false,true,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 87853) ^ ((87853-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 87853 2 ((87853-1)/2) [false,true,true,false,true,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 87853) ^ ((87853-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 87853 2 ((87853-1)/3) [false,false,true,false,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7321 : (2 : ZMod 87853) ^ ((87853-1)/7321) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 87853 2 ((87853-1)/7321) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p7321,h7321,True.intro⟩

end A154258.SharpPrimes
