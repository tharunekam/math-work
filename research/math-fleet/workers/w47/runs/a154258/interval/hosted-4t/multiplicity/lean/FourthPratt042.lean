import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt041
import FourthPratt003
import FourthPratt038
import FourthPratt024
import FourthPratt006
import FourthPratt031
import FourthPratt021
import FourthPratt002
import FourthPratt022
import FourthPratt012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_1187562412339 : Nat.Prime 1187562412339 := by
  apply prime_of_checked 1187562412339 3 [2,3,107,1849785689] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1187562412339)^((1187562412339-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1187562412339)^((1187562412339-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 1187562412339)^((1187562412339-1)/107)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1849785689 : (3 : ZMod 1187562412339)^((1187562412339-1)/1849785689)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_107,h107,prime_1849785689,h1849785689,True.intro⟩

theorem prime_11519 : Nat.Prime 11519 := by
  apply prime_of_checked 11519 7 [2,13,443] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 11519)^((11519-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 11519)^((11519-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (7 : ZMod 11519)^((11519-1)/443)≠1 := power_ne_one [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_443,h443,True.intro⟩

theorem prime_3593929 : Nat.Prime 3593929 := by
  apply prime_of_checked 3593929 7 [2,2,2,3,13,11519] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3593929)^((3593929-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3593929)^((3593929-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 3593929)^((3593929-1)/13)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11519 : (7 : ZMod 3593929)^((3593929-1)/11519)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_11519,h11519,True.intro⟩

theorem prime_1610080193 : Nat.Prime 1610080193 := by
  apply prime_of_checked 1610080193 3 [2,2,2,2,2,2,7,3593929] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1610080193)^((1610080193-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1610080193)^((1610080193-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3593929 : (3 : ZMod 1610080193)^((1610080193-1)/3593929)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_3593929,h3593929,True.intro⟩

theorem prime_1101294852013 : Nat.Prime 1101294852013 := by
  apply prime_of_checked 1101294852013 2 [2,2,3,3,19,1610080193] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1101294852013)^((1101294852013-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1101294852013)^((1101294852013-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1101294852013)^((1101294852013-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1610080193 : (2 : ZMod 1101294852013)^((1101294852013-1)/1610080193)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_19,h19,prime_1610080193,h1610080193,True.intro⟩

theorem prime_1307 : Nat.Prime 1307 := by
  decide +kernel

theorem prime_8581 : Nat.Prime 8581 := by
  decide +kernel

theorem prime_394727 : Nat.Prime 394727 := by
  apply prime_of_checked 394727 5 [2,23,8581] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 394727)^((394727-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 394727)^((394727-1)/23)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8581 : (5 : ZMod 394727)^((394727-1)/8581)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_8581,h8581,True.intro⟩

theorem prime_2063632757 : Nat.Prime 2063632757 := by
  apply prime_of_checked 2063632757 2 [2,2,1307,394727] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2063632757)^((2063632757-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1307 : (2 : ZMod 2063632757)^((2063632757-1)/1307)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h394727 : (2 : ZMod 2063632757)^((2063632757-1)/394727)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_1307,h1307,prime_394727,h394727,True.intro⟩

theorem prime_495271861681 : Nat.Prime 495271861681 := by
  apply prime_of_checked 495271861681 34 [2,2,2,2,3,5,2063632757] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (34 : ZMod 495271861681)^((495271861681-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (34 : ZMod 495271861681)^((495271861681-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (34 : ZMod 495271861681)^((495271861681-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2063632757 : (34 : ZMod 495271861681)^((495271861681-1)/2063632757)≠1 := power_ne_one [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_2063632757,h2063632757,True.intro⟩

theorem prime_2687 : Nat.Prime 2687 := by
  decide +kernel

theorem prime_1327379 : Nat.Prime 1327379 := by
  apply prime_of_checked 1327379 2 [2,13,19,2687] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1327379)^((1327379-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1327379)^((1327379-1)/13)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1327379)^((1327379-1)/19)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2687 : (2 : ZMod 1327379)^((1327379-1)/2687)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_19,h19,prime_2687,h2687,True.intro⟩

theorem prime_2654759 : Nat.Prime 2654759 := by
  apply prime_of_checked 2654759 7 [2,1327379] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2654759)^((2654759-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1327379 : (7 : ZMod 2654759)^((2654759-1)/1327379)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1327379,h1327379,True.intro⟩

theorem prime_292023491 : Nat.Prime 292023491 := by
  apply prime_of_checked 292023491 6 [2,5,11,2654759] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 292023491)^((292023491-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 292023491)^((292023491-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 292023491)^((292023491-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2654759 : (6 : ZMod 292023491)^((292023491-1)/2654759)≠1 := power_ne_one [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_2654759,h2654759,True.intro⟩

theorem prime_2336187929 : Nat.Prime 2336187929 := by
  apply prime_of_checked 2336187929 3 [2,2,2,292023491] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2336187929)^((2336187929-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h292023491 : (3 : ZMod 2336187929)^((2336187929-1)/292023491)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_292023491,h292023491,True.intro⟩

theorem prime_495271840949 : Nat.Prime 495271840949 := by
  apply prime_of_checked 495271840949 2 [2,2,53,2336187929] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 495271840949)^((495271840949-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 495271840949)^((495271840949-1)/53)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2336187929 : (2 : ZMod 495271840949)^((495271840949-1)/2336187929)≠1 := power_ne_one [false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_53,h53,prime_2336187929,h2336187929,True.intro⟩

theorem prime_853 : Nat.Prime 853 := by
  decide +kernel

theorem prime_43037 : Nat.Prime 43037 := by
  apply prime_of_checked 43037 2 [2,2,7,29,53] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 43037)^((43037-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 43037)^((43037-1)/7)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 43037)^((43037-1)/29)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 43037)^((43037-1)/53)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_29,h29,prime_53,h53,True.intro⟩

theorem prime_495152046769 : Nat.Prime 495152046769 := by
  apply prime_of_checked 495152046769 11 [2,2,2,2,3,281,853,43037] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 495152046769)^((495152046769-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 495152046769)^((495152046769-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (11 : ZMod 495152046769)^((495152046769-1)/281)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (11 : ZMod 495152046769)^((495152046769-1)/853)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43037 : (11 : ZMod 495152046769)^((495152046769-1)/43037)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_281,h281,prime_853,h853,prime_43037,h43037,True.intro⟩

theorem prime_941 : Nat.Prime 941 := by
  decide +kernel

theorem prime_2587751 : Nat.Prime 2587751 := by
  apply prime_of_checked 2587751 11 [2,5,5,5,11,941] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2587751)^((2587751-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2587751)^((2587751-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2587751)^((2587751-1)/11)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h941 : (11 : ZMod 2587751)^((2587751-1)/941)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_11,h11,prime_941,h941,True.intro⟩

theorem prime_15526507 : Nat.Prime 15526507 := by
  apply prime_of_checked 15526507 3 [2,3,2587751] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 15526507)^((15526507-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 15526507)^((15526507-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2587751 : (3 : ZMod 15526507)^((15526507-1)/2587751)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2587751,h2587751,True.intro⟩

theorem prime_62106029 : Nat.Prime 62106029 := by
  apply prime_of_checked 62106029 2 [2,2,15526507] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 62106029)^((62106029-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15526507 : (2 : ZMod 62106029)^((62106029-1)/15526507)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_15526507,h15526507,True.intro⟩

theorem prime_493121870261 : Nat.Prime 493121870261 := by
  apply prime_of_checked 493121870261 2 [2,2,5,397,62106029] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 493121870261)^((493121870261-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 493121870261)^((493121870261-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (2 : ZMod 493121870261)^((493121870261-1)/397)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h62106029 : (2 : ZMod 493121870261)^((493121870261-1)/62106029)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_397,h397,prime_62106029,h62106029,True.intro⟩

theorem prime_2423 : Nat.Prime 2423 := by
  decide +kernel

theorem prime_1865711 : Nat.Prime 1865711 := by
  apply prime_of_checked 1865711 14 [2,5,7,11,2423] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 1865711)^((1865711-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 1865711)^((1865711-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 1865711)^((1865711-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (14 : ZMod 1865711)^((1865711-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2423 : (14 : ZMod 1865711)^((1865711-1)/2423)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_11,h11,prime_2423,h2423,True.intro⟩

theorem prime_1626899993 : Nat.Prime 1626899993 := by
  apply prime_of_checked 1626899993 3 [2,2,2,109,1865711] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1626899993)^((1626899993-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 1626899993)^((1626899993-1)/109)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1865711 : (3 : ZMod 1626899993)^((1626899993-1)/1865711)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_109,h109,prime_1865711,h1865711,True.intro⟩

theorem prime_3000003587093 : Nat.Prime 3000003587093 := by
  apply prime_of_checked 3000003587093 2 [2,2,461,1626899993] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000003587093)^((3000003587093-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h461 : (2 : ZMod 3000003587093)^((3000003587093-1)/461)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1626899993 : (2 : ZMod 3000003587093)^((3000003587093-1)/1626899993)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_461,h461,prime_1626899993,h1626899993,True.intro⟩

theorem prime_18223 : Nat.Prime 18223 := by
  apply prime_of_checked 18223 3 [2,3,3037] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 18223)^((18223-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 18223)^((18223-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3037 : (3 : ZMod 18223)^((18223-1)/3037)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3037,h3037,True.intro⟩

theorem prime_218677 : Nat.Prime 218677 := by
  apply prime_of_checked 218677 2 [2,2,3,18223] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 218677)^((218677-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 218677)^((218677-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18223 : (2 : ZMod 218677)^((218677-1)/18223)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_18223,h18223,True.intro⟩

theorem prime_45922171 : Nat.Prime 45922171 := by
  apply prime_of_checked 45922171 7 [2,3,5,7,218677] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 45922171)^((45922171-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 45922171)^((45922171-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 45922171)^((45922171-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 45922171)^((45922171-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h218677 : (7 : ZMod 45922171)^((45922171-1)/218677)≠1 := power_ne_one [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_218677,h218677,True.intro⟩

theorem prime_3000003587089 : Nat.Prime 3000003587089 := by
  apply prime_of_checked 3000003587089 7 [2,2,2,2,3,1361,45922171] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000003587089)^((3000003587089-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3000003587089)^((3000003587089-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1361 : (7 : ZMod 3000003587089)^((3000003587089-1)/1361)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45922171 : (7 : ZMod 3000003587089)^((3000003587089-1)/45922171)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1361,h1361,prime_45922171,h45922171,True.intro⟩

theorem prime_16369 : Nat.Prime 16369 := by
  apply prime_of_checked 16369 7 [2,2,2,2,3,11,31] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 16369)^((16369-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 16369)^((16369-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 16369)^((16369-1)/11)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 16369)^((16369-1)/31)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_31,h31,True.intro⟩

theorem prime_39482029 : Nat.Prime 39482029 := by
  apply prime_of_checked 39482029 10 [2,2,3,3,67,16369] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 39482029)^((39482029-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 39482029)^((39482029-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (10 : ZMod 39482029)^((39482029-1)/67)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16369 : (10 : ZMod 39482029)^((39482029-1)/16369)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_67,h67,prime_16369,h16369,True.intro⟩

theorem prime_3000002491537 : Nat.Prime 3000002491537 := by
  apply prime_of_checked 3000002491537 5 [2,2,2,2,3,1583,39482029] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002491537)^((3000002491537-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000002491537)^((3000002491537-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1583 : (5 : ZMod 3000002491537)^((3000002491537-1)/1583)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h39482029 : (5 : ZMod 3000002491537)^((3000002491537-1)/39482029)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1583,h1583,prime_39482029,h39482029,True.intro⟩

theorem prime_3169 : Nat.Prime 3169 := by
  decide +kernel

theorem prime_789473957 : Nat.Prime 789473957 := by
  apply prime_of_checked 789473957 2 [2,2,61,1021,3169] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 789473957)^((789473957-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 789473957)^((789473957-1)/61)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1021 : (2 : ZMod 789473957)^((789473957-1)/1021)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3169 : (2 : ZMod 789473957)^((789473957-1)/3169)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_61,h61,prime_1021,h1021,prime_3169,h3169,True.intro⟩

end A154258.FourthWindowPrimes
