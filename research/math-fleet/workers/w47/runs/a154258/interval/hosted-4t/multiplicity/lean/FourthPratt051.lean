import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt004
import FourthPratt010
import FourthPratt008
import FourthPratt006
import FourthPratt045
import FourthPratt027
import FourthPratt032
import FourthPratt017
import FourthPratt003
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_26077033 : Nat.Prime 26077033 := by
  apply prime_of_checked 26077033 5 [2,2,2,3,3,3,23,29,181] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 26077033)^((26077033-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 26077033)^((26077033-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 26077033)^((26077033-1)/23)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 26077033)^((26077033-1)/29)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 26077033)^((26077033-1)/181)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_23,h23,prime_29,h29,prime_181,h181,True.intro⟩

theorem prime_71294608223 : Nat.Prime 71294608223 := by
  apply prime_of_checked 71294608223 5 [2,1367,26077033] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,true,true,false,false,false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 71294608223)^((71294608223-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,true,true,false,false,false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1367 : (5 : ZMod 71294608223)^((71294608223-1)/1367)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26077033 : (5 : ZMod 71294608223)^((71294608223-1)/26077033)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1367,h1367,prime_26077033,h26077033,True.intro⟩

theorem prime_2994373545367 : Nat.Prime 2994373545367 := by
  apply prime_of_checked 2994373545367 3 [2,3,7,71294608223] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2994373545367)^((2994373545367-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2994373545367)^((2994373545367-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2994373545367)^((2994373545367-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71294608223 : (3 : ZMod 2994373545367)^((2994373545367-1)/71294608223)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_71294608223,h71294608223,True.intro⟩

theorem prime_83177042551 : Nat.Prime 83177042551 := by
  apply prime_of_checked 83177042551 3 [2,3,5,5,7,313,337,751] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 83177042551)^((83177042551-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 83177042551)^((83177042551-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 83177042551)^((83177042551-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 83177042551)^((83177042551-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 83177042551)^((83177042551-1)/313)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h337 : (3 : ZMod 83177042551)^((83177042551-1)/337)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h751 : (3 : ZMod 83177042551)^((83177042551-1)/751)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_7,h7,prime_313,h313,prime_337,h337,prime_751,h751,True.intro⟩

theorem prime_2994373531837 : Nat.Prime 2994373531837 := by
  apply prime_of_checked 2994373531837 2 [2,2,3,3,83177042551] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994373531837)^((2994373531837-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994373531837)^((2994373531837-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83177042551 : (2 : ZMod 2994373531837)^((2994373531837-1)/83177042551)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_83177042551,h83177042551,True.intro⟩

theorem prime_4861 : Nat.Prime 4861 := by
  decide +kernel

theorem prime_3251 : Nat.Prime 3251 := by
  decide +kernel

theorem prime_61599949 : Nat.Prime 61599949 := by
  apply prime_of_checked 61599949 6 [2,2,3,1579,3251] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 61599949)^((61599949-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 61599949)^((61599949-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1579 : (6 : ZMod 61599949)^((61599949-1)/1579)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3251 : (6 : ZMod 61599949)^((61599949-1)/3251)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1579,h1579,prime_3251,h3251,True.intro⟩

theorem prime_2994373520891 : Nat.Prime 2994373520891 := by
  apply prime_of_checked 2994373520891 6 [2,5,4861,61599949] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2994373520891)^((2994373520891-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2994373520891)^((2994373520891-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4861 : (6 : ZMod 2994373520891)^((2994373520891-1)/4861)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61599949 : (6 : ZMod 2994373520891)^((2994373520891-1)/61599949)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_4861,h4861,prime_61599949,h61599949,True.intro⟩

theorem prime_12881131 : Nat.Prime 12881131 := by
  apply prime_of_checked 12881131 2 [2,3,5,139,3089] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12881131)^((12881131-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12881131)^((12881131-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12881131)^((12881131-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 12881131)^((12881131-1)/139)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3089 : (2 : ZMod 12881131)^((12881131-1)/3089)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_139,h139,prime_3089,h3089,True.intro⟩

theorem prime_2994373474523 : Nat.Prime 2994373474523 := by
  apply prime_of_checked 2994373474523 2 [2,47,2473,12881131] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994373474523)^((2994373474523-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2994373474523)^((2994373474523-1)/47)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2473 : (2 : ZMod 2994373474523)^((2994373474523-1)/2473)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12881131 : (2 : ZMod 2994373474523)^((2994373474523-1)/12881131)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_2473,h2473,prime_12881131,h12881131,True.intro⟩

theorem prime_5381 : Nat.Prime 5381 := by
  decide +kernel

theorem prime_43049 : Nat.Prime 43049 := by
  apply prime_of_checked 43049 3 [2,2,2,5381] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 43049)^((43049-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5381 : (3 : ZMod 43049)^((43049-1)/5381)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5381,h5381,True.intro⟩

theorem prime_1913 : Nat.Prime 1913 := by
  decide +kernel

theorem prime_772853 : Nat.Prime 772853 := by
  apply prime_of_checked 772853 2 [2,2,101,1913] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 772853)^((772853-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 772853)^((772853-1)/101)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1913 : (2 : ZMod 772853)^((772853-1)/1913)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_101,h101,prime_1913,h1913,True.intro⟩

theorem prime_2994349391731 : Nat.Prime 2994349391731 := by
  apply prime_of_checked 2994349391731 3 [2,3,3,5,43049,772853] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2994349391731)^((2994349391731-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2994349391731)^((2994349391731-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2994349391731)^((2994349391731-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43049 : (3 : ZMod 2994349391731)^((2994349391731-1)/43049)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h772853 : (3 : ZMod 2994349391731)^((2994349391731-1)/772853)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_43049,h43049,prime_772853,h772853,True.intro⟩

theorem prime_992269 : Nat.Prime 992269 := by
  apply prime_of_checked 992269 6 [2,2,3,3,43,641] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 992269)^((992269-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 992269)^((992269-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 992269)^((992269-1)/43)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h641 : (6 : ZMod 992269)^((992269-1)/641)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_43,h43,prime_641,h641,True.intro⟩

theorem prime_206391953 : Nat.Prime 206391953 := by
  apply prime_of_checked 206391953 3 [2,2,2,2,13,992269] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 206391953)^((206391953-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 206391953)^((206391953-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h992269 : (3 : ZMod 206391953)^((206391953-1)/992269)≠1 := power_ne_one [false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_992269,h992269,True.intro⟩

theorem prime_412783907 : Nat.Prime 412783907 := by
  apply prime_of_checked 412783907 2 [2,206391953] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 412783907)^((412783907-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h206391953 : (2 : ZMod 412783907)^((412783907-1)/206391953)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_206391953,h206391953,True.intro⟩

theorem prime_2994334461379 : Nat.Prime 2994334461379 := by
  apply prime_of_checked 2994334461379 2 [2,3,3,13,31,412783907] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994334461379)^((2994334461379-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994334461379)^((2994334461379-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2994334461379)^((2994334461379-1)/13)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2994334461379)^((2994334461379-1)/31)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h412783907 : (2 : ZMod 2994334461379)^((2994334461379-1)/412783907)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_31,h31,prime_412783907,h412783907,True.intro⟩

theorem prime_17239 : Nat.Prime 17239 := by
  apply prime_of_checked 17239 6 [2,3,13,13,17] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 17239)^((17239-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 17239)^((17239-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 17239)^((17239-1)/13)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 17239)^((17239-1)/17)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_13,h13,prime_17,h17,True.intro⟩

theorem prime_15817 : Nat.Prime 15817 := by
  apply prime_of_checked 15817 5 [2,2,2,3,659] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 15817)^((15817-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15817)^((15817-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h659 : (5 : ZMod 15817)^((15817-1)/659)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_659,h659,True.intro⟩

theorem prime_94903 : Nat.Prime 94903 := by
  apply prime_of_checked 94903 3 [2,3,15817] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 94903)^((94903-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 94903)^((94903-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15817 : (3 : ZMod 94903)^((94903-1)/15817)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_15817,h15817,True.intro⟩

theorem prime_2993940055111 : Nat.Prime 2993940055111 := by
  apply prime_of_checked 2993940055111 3 [2,3,5,61,17239,94903] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2993940055111)^((2993940055111-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2993940055111)^((2993940055111-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2993940055111)^((2993940055111-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 2993940055111)^((2993940055111-1)/61)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17239 : (3 : ZMod 2993940055111)^((2993940055111-1)/17239)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h94903 : (3 : ZMod 2993940055111)^((2993940055111-1)/94903)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_61,h61,prime_17239,h17239,prime_94903,h94903,True.intro⟩

theorem prime_2063 : Nat.Prime 2063 := by
  decide +kernel

theorem prime_2352377011 : Nat.Prime 2352377011 := by
  apply prime_of_checked 2352377011 2 [2,3,5,191,199,2063] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2352377011)^((2352377011-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2352377011)^((2352377011-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2352377011)^((2352377011-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 2352377011)^((2352377011-1)/191)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 2352377011)^((2352377011-1)/199)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2063 : (2 : ZMod 2352377011)^((2352377011-1)/2063)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_191,h191,prime_199,h199,prime_2063,h2063,True.intro⟩

theorem prime_28228524133 : Nat.Prime 28228524133 := by
  apply prime_of_checked 28228524133 2 [2,2,3,2352377011] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 28228524133)^((28228524133-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 28228524133)^((28228524133-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2352377011 : (2 : ZMod 28228524133)^((28228524133-1)/2352377011)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_2352377011,h2352377011,True.intro⟩

theorem prime_2992223558099 : Nat.Prime 2992223558099 := by
  apply prime_of_checked 2992223558099 2 [2,53,28228524133] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2992223558099)^((2992223558099-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 2992223558099)^((2992223558099-1)/53)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h28228524133 : (2 : ZMod 2992223558099)^((2992223558099-1)/28228524133)≠1 := power_ne_one [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_53,h53,prime_28228524133,h28228524133,True.intro⟩

theorem prime_1321 : Nat.Prime 1321 := by
  decide +kernel

theorem prime_2393 : Nat.Prime 2393 := by
  decide +kernel

theorem prime_2953 : Nat.Prime 2953 := by
  decide +kernel

theorem prime_11813 : Nat.Prime 11813 := by
  apply prime_of_checked 11813 2 [2,2,2953] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11813)^((11813-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2953 : (2 : ZMod 11813)^((11813-1)/2953)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2953,h2953,True.intro⟩

theorem prime_1493708015561 : Nat.Prime 1493708015561 := by
  apply prime_of_checked 1493708015561 3 [2,2,2,5,1321,2393,11813] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1493708015561)^((1493708015561-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1493708015561)^((1493708015561-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1321 : (3 : ZMod 1493708015561)^((1493708015561-1)/1321)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2393 : (3 : ZMod 1493708015561)^((1493708015561-1)/2393)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11813 : (3 : ZMod 1493708015561)^((1493708015561-1)/11813)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_1321,h1321,prime_2393,h2393,prime_11813,h11813,True.intro⟩

theorem prime_2987416031123 : Nat.Prime 2987416031123 := by
  apply prime_of_checked 2987416031123 2 [2,1493708015561] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2987416031123)^((2987416031123-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1493708015561 : (2 : ZMod 2987416031123)^((2987416031123-1)/1493708015561)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1493708015561,h1493708015561,True.intro⟩

theorem prime_1597 : Nat.Prime 1597 := by
  decide +kernel

theorem prime_27751 : Nat.Prime 27751 := by
  apply prime_of_checked 27751 3 [2,3,5,5,5,37] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 27751)^((27751-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 27751)^((27751-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 27751)^((27751-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 27751)^((27751-1)/37)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_37,h37,True.intro⟩

theorem prime_610523 : Nat.Prime 610523 := by
  apply prime_of_checked 610523 2 [2,11,27751] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 610523)^((610523-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 610523)^((610523-1)/11)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h27751 : (2 : ZMod 610523)^((610523-1)/27751)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_27751,h27751,True.intro⟩

end A154258.FourthWindowPrimes
