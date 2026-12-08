import KernelPratt
import FourthPratt001
import FourthPratt032
import FourthPratt005
import FourthPratt002
import FourthPratt003
import FourthPratt020
import FourthPratt014
import FourthPratt012
import FourthPratt021
import FourthPratt030
import FourthPratt004
import FourthPratt006
import FourthPratt023
import FourthPratt007
import FourthPratt010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_3086419849 : Nat.Prime 3086419849 := by
  apply prime_of_checked 3086419849 11 [2,2,2,3,1867,68881] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 3086419849)^((3086419849-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 3086419849)^((3086419849-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1867 : (11 : ZMod 3086419849)^((3086419849-1)/1867)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h68881 : (11 : ZMod 3086419849)^((3086419849-1)/68881)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1867,h1867,prime_68881,h68881,True.intro⟩

theorem prime_3000000093229 : Nat.Prime 3000000093229 := by
  apply prime_of_checked 3000000093229 6 [2,2,3,3,3,3,3,3086419849] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000000093229)^((3000000093229-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000000093229)^((3000000093229-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3086419849 : (6 : ZMod 3000000093229)^((3000000093229-1)/3086419849)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3086419849,h3086419849,True.intro⟩

theorem prime_63487 : Nat.Prime 63487 := by
  apply prime_of_checked 63487 3 [2,3,3,3527] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 63487)^((63487-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 63487)^((63487-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3527 : (3 : ZMod 63487)^((63487-1)/3527)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3527,h3527,True.intro⟩

theorem prime_4825013 : Nat.Prime 4825013 := by
  apply prime_of_checked 4825013 2 [2,2,19,63487] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4825013)^((4825013-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 4825013)^((4825013-1)/19)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h63487 : (2 : ZMod 4825013)^((4825013-1)/63487)≠1 := power_ne_one [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_63487,h63487,True.intro⟩

theorem prime_386001041 : Nat.Prime 386001041 := by
  apply prime_of_checked 386001041 3 [2,2,2,2,5,4825013] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 386001041)^((386001041-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 386001041)^((386001041-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4825013 : (3 : ZMod 386001041)^((386001041-1)/4825013)≠1 := power_ne_one [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_4825013,h4825013,True.intro⟩

theorem prime_3000000090653 : Nat.Prime 3000000090653 := by
  apply prime_of_checked 3000000090653 2 [2,2,29,67,386001041] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000090653)^((3000000090653-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 3000000090653)^((3000000090653-1)/29)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 3000000090653)^((3000000090653-1)/67)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h386001041 : (2 : ZMod 3000000090653)^((3000000090653-1)/386001041)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_29,h29,prime_67,h67,prime_386001041,h386001041,True.intro⟩

theorem prime_2803 : Nat.Prime 2803 := by
  decide +kernel

theorem prime_289017331 : Nat.Prime 289017331 := by
  apply prime_of_checked 289017331 2 [2,3,5,7,491,2803] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 289017331)^((289017331-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 289017331)^((289017331-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 289017331)^((289017331-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 289017331)^((289017331-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (2 : ZMod 289017331)^((289017331-1)/491)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2803 : (2 : ZMod 289017331)^((289017331-1)/2803)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_491,h491,prime_2803,h2803,True.intro⟩

theorem prime_2890173311 : Nat.Prime 2890173311 := by
  apply prime_of_checked 2890173311 7 [2,5,289017331] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2890173311)^((2890173311-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2890173311)^((2890173311-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h289017331 : (7 : ZMod 2890173311)^((2890173311-1)/289017331)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_289017331,h289017331,True.intro⟩

theorem prime_2999999896819 : Nat.Prime 2999999896819 := by
  apply prime_of_checked 2999999896819 2 [2,3,173,2890173311] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999896819)^((2999999896819-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999896819)^((2999999896819-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 2999999896819)^((2999999896819-1)/173)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2890173311 : (2 : ZMod 2999999896819)^((2999999896819-1)/2890173311)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_173,h173,prime_2890173311,h2890173311,True.intro⟩

theorem prime_26849 : Nat.Prime 26849 := by
  apply prime_of_checked 26849 3 [2,2,2,2,2,839] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 26849)^((26849-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h839 : (3 : ZMod 26849)^((26849-1)/839)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_839,h839,True.intro⟩

theorem prime_440269903 : Nat.Prime 440269903 := by
  apply prime_of_checked 440269903 5 [2,3,3,911,26849] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 440269903)^((440269903-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 440269903)^((440269903-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h911 : (5 : ZMod 440269903)^((440269903-1)/911)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h26849 : (5 : ZMod 440269903)^((440269903-1)/26849)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_911,h911,prime_26849,h26849,True.intro⟩

theorem prime_2999999119043 : Nat.Prime 2999999119043 := by
  apply prime_of_checked 2999999119043 2 [2,3407,440269903] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999119043)^((2999999119043-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3407 : (2 : ZMod 2999999119043)^((2999999119043-1)/3407)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h440269903 : (2 : ZMod 2999999119043)^((2999999119043-1)/440269903)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3407,h3407,prime_440269903,h440269903,True.intro⟩

theorem prime_15877 : Nat.Prime 15877 := by
  apply prime_of_checked 15877 5 [2,2,3,3,3,3,7,7] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 15877)^((15877-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15877)^((15877-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 15877)^((15877-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_7,h7,True.intro⟩

theorem prime_65929 : Nat.Prime 65929 := by
  apply prime_of_checked 65929 7 [2,2,2,3,41,67] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 65929)^((65929-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 65929)^((65929-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (7 : ZMod 65929)^((65929-1)/41)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 65929)^((65929-1)/67)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_41,h41,prime_67,h67,True.intro⟩

theorem prime_2999999064779 : Nat.Prime 2999999064779 := by
  apply prime_of_checked 2999999064779 2 [2,1433,15877,65929] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999064779)^((2999999064779-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1433 : (2 : ZMod 2999999064779)^((2999999064779-1)/1433)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15877 : (2 : ZMod 2999999064779)^((2999999064779-1)/15877)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h65929 : (2 : ZMod 2999999064779)^((2999999064779-1)/65929)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1433,h1433,prime_15877,h15877,prime_65929,h65929,True.intro⟩

theorem prime_10781 : Nat.Prime 10781 := by
  apply prime_of_checked 10781 10 [2,2,5,7,7,11] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 10781)^((10781-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 10781)^((10781-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 10781)^((10781-1)/7)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 10781)^((10781-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_7,h7,prime_11,h11,True.intro⟩

theorem prime_86249 : Nat.Prime 86249 := by
  apply prime_of_checked 86249 3 [2,2,2,10781] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 86249)^((86249-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10781 : (3 : ZMod 86249)^((86249-1)/10781)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_10781,h10781,True.intro⟩

theorem prime_301871501 : Nat.Prime 301871501 := by
  apply prime_of_checked 301871501 2 [2,2,5,5,5,7,86249] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 301871501)^((301871501-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 301871501)^((301871501-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 301871501)^((301871501-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h86249 : (2 : ZMod 301871501)^((301871501-1)/86249)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_7,h7,prime_86249,h86249,True.intro⟩

theorem prime_2999998976939 : Nat.Prime 2999998976939 := by
  apply prime_of_checked 2999998976939 2 [2,4969,301871501] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999998976939)^((2999998976939-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4969 : (2 : ZMod 2999998976939)^((2999998976939-1)/4969)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h301871501 : (2 : ZMod 2999998976939)^((2999998976939-1)/301871501)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_4969,h4969,prime_301871501,h301871501,True.intro⟩

theorem prime_11927 : Nat.Prime 11927 := by
  apply prime_of_checked 11927 5 [2,67,89] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 11927)^((11927-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 11927)^((11927-1)/67)≠1 := power_ne_one [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (5 : ZMod 11927)^((11927-1)/89)≠1 := power_ne_one [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_67,h67,prime_89,h89,True.intro⟩

theorem prime_673 : Nat.Prime 673 := by
  decide +kernel

theorem prime_1771337 : Nat.Prime 1771337 := by
  apply prime_of_checked 1771337 3 [2,2,2,7,47,673] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1771337)^((1771337-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1771337)^((1771337-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 1771337)^((1771337-1)/47)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (3 : ZMod 1771337)^((1771337-1)/673)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_47,h47,prime_673,h673,True.intro⟩

theorem prime_2999996568659 : Nat.Prime 2999996568659 := by
  apply prime_of_checked 2999996568659 2 [2,71,11927,1771337] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999996568659)^((2999996568659-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2999996568659)^((2999996568659-1)/71)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11927 : (2 : ZMod 2999996568659)^((2999996568659-1)/11927)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1771337 : (2 : ZMod 2999996568659)^((2999996568659-1)/1771337)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_71,h71,prime_11927,h11927,prime_1771337,h1771337,True.intro⟩

theorem prime_14177 : Nat.Prime 14177 := by
  apply prime_of_checked 14177 3 [2,2,2,2,2,443] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 14177)^((14177-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (3 : ZMod 14177)^((14177-1)/443)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_443,h443,True.intro⟩

theorem prime_75683 : Nat.Prime 75683 := by
  apply prime_of_checked 75683 2 [2,79,479] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 75683)^((75683-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 75683)^((75683-1)/79)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (2 : ZMod 75683)^((75683-1)/479)≠1 := power_ne_one [false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_79,h79,prime_479,h479,True.intro⟩

theorem prime_6437747347 : Nat.Prime 6437747347 := by
  apply prime_of_checked 6437747347 2 [2,3,14177,75683] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6437747347)^((6437747347-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6437747347)^((6437747347-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14177 : (2 : ZMod 6437747347)^((6437747347-1)/14177)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h75683 : (2 : ZMod 6437747347)^((6437747347-1)/75683)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_14177,h14177,prime_75683,h75683,True.intro⟩

theorem prime_2999990263703 : Nat.Prime 2999990263703 := by
  apply prime_of_checked 2999990263703 5 [2,233,6437747347] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999990263703)^((2999990263703-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (5 : ZMod 2999990263703)^((2999990263703-1)/233)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6437747347 : (5 : ZMod 2999990263703)^((2999990263703-1)/6437747347)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_233,h233,prime_6437747347,h6437747347,True.intro⟩

theorem prime_2237 : Nat.Prime 2237 := by
  decide +kernel

theorem prime_31319 : Nat.Prime 31319 := by
  apply prime_of_checked 31319 7 [2,7,2237] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 31319)^((31319-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 31319)^((31319-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2237 : (7 : ZMod 31319)^((31319-1)/2237)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_2237,h2237,True.intro⟩

theorem prime_62639 : Nat.Prime 62639 := by
  apply prime_of_checked 62639 11 [2,31319] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 62639)^((62639-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31319 : (11 : ZMod 62639)^((62639-1)/31319)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31319,h31319,True.intro⟩

theorem prime_2136741569 : Nat.Prime 2136741569 := by
  apply prime_of_checked 2136741569 3 [2,2,2,2,2,2,13,41,62639] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2136741569)^((2136741569-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2136741569)^((2136741569-1)/13)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 2136741569)^((2136741569-1)/41)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h62639 : (3 : ZMod 2136741569)^((2136741569-1)/62639)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_41,h41,prime_62639,h62639,True.intro⟩

theorem prime_2999985162877 : Nat.Prime 2999985162877 := by
  apply prime_of_checked 2999985162877 7 [2,2,3,3,3,13,2136741569] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999985162877)^((2999985162877-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999985162877)^((2999985162877-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 2999985162877)^((2999985162877-1)/13)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2136741569 : (7 : ZMod 2999985162877)^((2999985162877-1)/2136741569)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_13,h13,prime_2136741569,h2136741569,True.intro⟩

theorem prime_8059 : Nat.Prime 8059 := by
  decide +kernel

theorem prime_10428347 : Nat.Prime 10428347 := by
  apply prime_of_checked 10428347 2 [2,647,8059] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10428347)^((10428347-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h647 : (2 : ZMod 10428347)^((10428347-1)/647)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8059 : (2 : ZMod 10428347)^((10428347-1)/8059)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_647,h647,prime_8059,h8059,True.intro⟩

theorem prime_8196680743 : Nat.Prime 8196680743 := by
  apply prime_of_checked 8196680743 3 [2,3,131,10428347] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 8196680743)^((8196680743-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8196680743)^((8196680743-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 8196680743)^((8196680743-1)/131)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10428347 : (3 : ZMod 8196680743)^((8196680743-1)/10428347)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_131,h131,prime_10428347,h10428347,True.intro⟩

end A154258.FourthWindowPrimes
