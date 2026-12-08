import KernelPratt
import FourthPratt001
import FourthPratt044
import FourthPratt002
import FourthPratt017
import FourthPratt035
import FourthPratt018
import FourthPratt010
import FourthPratt005
import FourthPratt038
import FourthPratt004
import FourthPratt030
import FourthPratt003
import FourthPratt014
import FourthPratt015
import FourthPratt012
import FourthPratt032

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_500000383271 : Nat.Prime 500000383271 := by
  apply prime_of_checked 500000383271 14 [2,5,43,1162791589] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 500000383271)^((500000383271-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 500000383271)^((500000383271-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (14 : ZMod 500000383271)^((500000383271-1)/43)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1162791589 : (14 : ZMod 500000383271)^((500000383271-1)/1162791589)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_43,h43,prime_1162791589,h1162791589,True.intro⟩

theorem prime_3000002299627 : Nat.Prime 3000002299627 := by
  apply prime_of_checked 3000002299627 3 [2,3,500000383271] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002299627)^((3000002299627-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002299627)^((3000002299627-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000383271 : (3 : ZMod 3000002299627)^((3000002299627-1)/500000383271)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000383271,h500000383271,True.intro⟩

theorem prime_2473 : Nat.Prime 2473 := by
  decide +kernel

theorem prime_5261 : Nat.Prime 5261 := by
  decide +kernel

theorem prime_606551213 : Nat.Prime 606551213 := by
  apply prime_of_checked 606551213 3 [2,2,19,37,41,5261] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 606551213)^((606551213-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 606551213)^((606551213-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 606551213)^((606551213-1)/37)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 606551213)^((606551213-1)/41)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5261 : (3 : ZMod 606551213)^((606551213-1)/5261)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_37,h37,prime_41,h41,prime_5261,h5261,True.intro⟩

theorem prime_3000002299499 : Nat.Prime 3000002299499 := by
  apply prime_of_checked 3000002299499 2 [2,2473,606551213] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002299499)^((3000002299499-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2473 : (2 : ZMod 3000002299499)^((3000002299499-1)/2473)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h606551213 : (2 : ZMod 3000002299499)^((3000002299499-1)/606551213)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2473,h2473,prime_606551213,h606551213,True.intro⟩

theorem prime_31511 : Nat.Prime 31511 := by
  apply prime_of_checked 31511 7 [2,5,23,137] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 31511)^((31511-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 31511)^((31511-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 31511)^((31511-1)/23)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (7 : ZMod 31511)^((31511-1)/137)≠1 := power_ne_one [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_23,h23,prime_137,h137,True.intro⟩

theorem prime_428851 : Nat.Prime 428851 := by
  apply prime_of_checked 428851 11 [2,3,3,5,5,953] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 428851)^((428851-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 428851)^((428851-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 428851)^((428851-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h953 : (11 : ZMod 428851)^((428851-1)/953)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_953,h953,True.intro⟩

theorem prime_3000002297143 : Nat.Prime 3000002297143 := by
  apply prime_of_checked 3000002297143 3 [2,3,37,31511,428851] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002297143)^((3000002297143-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002297143)^((3000002297143-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 3000002297143)^((3000002297143-1)/37)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31511 : (3 : ZMod 3000002297143)^((3000002297143-1)/31511)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h428851 : (3 : ZMod 3000002297143)^((3000002297143-1)/428851)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_37,h37,prime_31511,h31511,prime_428851,h428851,True.intro⟩

theorem prime_8929 : Nat.Prime 8929 := by
  decide +kernel

theorem prime_133327 : Nat.Prime 133327 := by
  apply prime_of_checked 133327 3 [2,3,3,3,3,823] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 133327)^((133327-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 133327)^((133327-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h823 : (3 : ZMod 133327)^((133327-1)/823)≠1 := power_ne_one [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_823,h823,True.intro⟩

theorem prime_3733157 : Nat.Prime 3733157 := by
  apply prime_of_checked 3733157 2 [2,2,7,133327] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3733157)^((3733157-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3733157)^((3733157-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h133327 : (2 : ZMod 3733157)^((3733157-1)/133327)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_133327,h133327,True.intro⟩

theorem prime_3000002296771 : Nat.Prime 3000002296771 := by
  apply prime_of_checked 3000002296771 2 [2,3,3,5,8929,3733157] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002296771)^((3000002296771-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002296771)^((3000002296771-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000002296771)^((3000002296771-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8929 : (2 : ZMod 3000002296771)^((3000002296771-1)/8929)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3733157 : (2 : ZMod 3000002296771)^((3000002296771-1)/3733157)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_8929,h8929,prime_3733157,h3733157,True.intro⟩

theorem prime_93901 : Nat.Prime 93901 := by
  apply prime_of_checked 93901 2 [2,2,3,5,5,313] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 93901)^((93901-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 93901)^((93901-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 93901)^((93901-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 93901)^((93901-1)/313)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_313,h313,True.intro⟩

theorem prime_409597 : Nat.Prime 409597 := by
  apply prime_of_checked 409597 5 [2,2,3,11,29,107] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 409597)^((409597-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 409597)^((409597-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 409597)^((409597-1)/11)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 409597)^((409597-1)/29)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 409597)^((409597-1)/107)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_29,h29,prime_107,h107,True.intro⟩

theorem prime_3000002295967 : Nat.Prime 3000002295967 := by
  apply prime_of_checked 3000002295967 3 [2,3,13,93901,409597] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002295967)^((3000002295967-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002295967)^((3000002295967-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 3000002295967)^((3000002295967-1)/13)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h93901 : (3 : ZMod 3000002295967)^((3000002295967-1)/93901)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h409597 : (3 : ZMod 3000002295967)^((3000002295967-1)/409597)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_93901,h93901,prime_409597,h409597,True.intro⟩

theorem prime_661 : Nat.Prime 661 := by
  decide +kernel

theorem prime_74250131 : Nat.Prime 74250131 := by
  apply prime_of_checked 74250131 2 [2,5,47,239,661] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 74250131)^((74250131-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 74250131)^((74250131-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 74250131)^((74250131-1)/47)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 74250131)^((74250131-1)/239)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h661 : (2 : ZMod 74250131)^((74250131-1)/661)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_47,h47,prime_239,h239,prime_661,h661,True.intro⟩

theorem prime_71428626023 : Nat.Prime 71428626023 := by
  apply prime_of_checked 71428626023 5 [2,13,37,74250131] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 71428626023)^((71428626023-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 71428626023)^((71428626023-1)/13)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 71428626023)^((71428626023-1)/37)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h74250131 : (5 : ZMod 71428626023)^((71428626023-1)/74250131)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_37,h37,prime_74250131,h74250131,True.intro⟩

theorem prime_3000002292967 : Nat.Prime 3000002292967 := by
  apply prime_of_checked 3000002292967 6 [2,3,7,71428626023] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000002292967)^((3000002292967-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000002292967)^((3000002292967-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 3000002292967)^((3000002292967-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71428626023 : (6 : ZMod 3000002292967)^((3000002292967-1)/71428626023)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_71428626023,h71428626023,True.intro⟩

theorem prime_9343 : Nat.Prime 9343 := by
  decide +kernel

theorem prime_445967 : Nat.Prime 445967 := by
  apply prime_of_checked 445967 5 [2,31,7193] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 445967)^((445967-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 445967)^((445967-1)/31)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7193 : (5 : ZMod 445967)^((445967-1)/7193)≠1 := power_ne_one [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_7193,h7193,True.intro⟩

theorem prime_26758021 : Nat.Prime 26758021 := by
  apply prime_of_checked 26758021 7 [2,2,3,5,445967] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 26758021)^((26758021-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 26758021)^((26758021-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 26758021)^((26758021-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h445967 : (7 : ZMod 26758021)^((26758021-1)/445967)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_445967,h445967,True.intro⟩

theorem prime_3000002282437 : Nat.Prime 3000002282437 := by
  apply prime_of_checked 3000002282437 5 [2,2,3,9343,26758021] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002282437)^((3000002282437-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000002282437)^((3000002282437-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9343 : (5 : ZMod 3000002282437)^((3000002282437-1)/9343)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26758021 : (5 : ZMod 3000002282437)^((3000002282437-1)/26758021)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_9343,h9343,prime_26758021,h26758021,True.intro⟩

theorem prime_821 : Nat.Prime 821 := by
  decide +kernel

theorem prime_16666679303 : Nat.Prime 16666679303 := by
  apply prime_of_checked 16666679303 5 [2,7,13,71,821,1571] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 16666679303)^((16666679303-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 16666679303)^((16666679303-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 16666679303)^((16666679303-1)/13)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 16666679303)^((16666679303-1)/71)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h821 : (5 : ZMod 16666679303)^((16666679303-1)/821)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1571 : (5 : ZMod 16666679303)^((16666679303-1)/1571)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_13,h13,prime_71,h71,prime_821,h821,prime_1571,h1571,True.intro⟩

theorem prime_3000002274541 : Nat.Prime 3000002274541 := by
  apply prime_of_checked 3000002274541 2 [2,2,3,3,5,16666679303] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002274541)^((3000002274541-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002274541)^((3000002274541-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000002274541)^((3000002274541-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16666679303 : (2 : ZMod 3000002274541)^((3000002274541-1)/16666679303)≠1 := power_ne_one [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_16666679303,h16666679303,True.intro⟩

theorem prime_9118049 : Nat.Prime 9118049 := by
  apply prime_of_checked 9118049 3 [2,2,2,2,2,83,3433] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 9118049)^((9118049-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 9118049)^((9118049-1)/83)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3433 : (3 : ZMod 9118049)^((9118049-1)/3433)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_83,h83,prime_3433,h3433,True.intro⟩

theorem prime_3000002245883 : Nat.Prime 3000002245883 := by
  apply prime_of_checked 3000002245883 2 [2,17,9677,9118049] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002245883)^((3000002245883-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3000002245883)^((3000002245883-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h9677 : (2 : ZMod 3000002245883)^((3000002245883-1)/9677)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9118049 : (2 : ZMod 3000002245883)^((3000002245883-1)/9118049)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_9677,h9677,prime_9118049,h9118049,True.intro⟩

theorem prime_4813 : Nat.Prime 4813 := by
  decide +kernel

theorem prime_48131 : Nat.Prime 48131 := by
  apply prime_of_checked 48131 6 [2,5,4813] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 48131)^((48131-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 48131)^((48131-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4813 : (6 : ZMod 48131)^((48131-1)/4813)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_4813,h4813,True.intro⟩

theorem prime_944393 : Nat.Prime 944393 := by
  apply prime_of_checked 944393 3 [2,2,2,97,1217] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 944393)^((944393-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 944393)^((944393-1)/97)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1217 : (3 : ZMod 944393)^((944393-1)/1217)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_97,h97,prime_1217,h1217,True.intro⟩

theorem prime_3000002245879 : Nat.Prime 3000002245879 := by
  apply prime_of_checked 3000002245879 3 [2,3,11,48131,944393] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002245879)^((3000002245879-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002245879)^((3000002245879-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 3000002245879)^((3000002245879-1)/11)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h48131 : (3 : ZMod 3000002245879)^((3000002245879-1)/48131)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h944393 : (3 : ZMod 3000002245879)^((3000002245879-1)/944393)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_48131,h48131,prime_944393,h944393,True.intro⟩

theorem prime_14831 : Nat.Prime 14831 := by
  apply prime_of_checked 14831 11 [2,5,1483] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 14831)^((14831-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 14831)^((14831-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1483 : (11 : ZMod 14831)^((14831-1)/1483)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_1483,h1483,True.intro⟩

theorem prime_29663 : Nat.Prime 29663 := by
  apply prime_of_checked 29663 5 [2,14831] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 29663)^((29663-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14831 : (5 : ZMod 29663)^((29663-1)/14831)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_14831,h14831,True.intro⟩

end A154258.FourthWindowPrimes
