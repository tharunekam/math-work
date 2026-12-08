import KernelPratt
import FourthPratt001
import FourthPratt010
import FourthPratt006
import FourthPratt002
import FourthPratt003
import FourthPratt009
import FourthPratt005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2985263744923 : Nat.Prime 2985263744923 := by
  apply prime_of_checked 2985263744923 5 [2,3,3,3,3,43,131,3271357] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2985263744923)^((2985263744923-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2985263744923)^((2985263744923-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 2985263744923)^((2985263744923-1)/43)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 2985263744923)^((2985263744923-1)/131)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3271357 : (5 : ZMod 2985263744923)^((2985263744923-1)/3271357)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_43,h43,prime_131,h131,prime_3271357,h3271357,True.intro⟩

theorem prime_13159 : Nat.Prime 13159 := by
  apply prime_of_checked 13159 3 [2,3,3,17,43] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 13159)^((13159-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 13159)^((13159-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 13159)^((13159-1)/17)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 13159)^((13159-1)/43)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_43,h43,True.intro⟩

theorem prime_2314859 : Nat.Prime 2314859 := by
  apply prime_of_checked 2314859 2 [2,7,7,13,23,79] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2314859)^((2314859-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2314859)^((2314859-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2314859)^((2314859-1)/13)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2314859)^((2314859-1)/23)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 2314859)^((2314859-1)/79)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_13,h13,prime_23,h23,prime_79,h79,True.intro⟩

theorem prime_2985200498939 : Nat.Prime 2985200498939 := by
  apply prime_of_checked 2985200498939 2 [2,7,7,13159,2314859] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985200498939)^((2985200498939-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2985200498939)^((2985200498939-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13159 : (2 : ZMod 2985200498939)^((2985200498939-1)/13159)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2314859 : (2 : ZMod 2985200498939)^((2985200498939-1)/2314859)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_13159,h13159,prime_2314859,h2314859,True.intro⟩

theorem prime_5171 : Nat.Prime 5171 := by
  decide +kernel

theorem prime_186157 : Nat.Prime 186157 := by
  apply prime_of_checked 186157 5 [2,2,3,3,5171] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 186157)^((186157-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 186157)^((186157-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5171 : (5 : ZMod 186157)^((186157-1)/5171)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5171,h5171,True.intro⟩

theorem prime_31274377 : Nat.Prime 31274377 := by
  apply prime_of_checked 31274377 15 [2,2,2,3,7,186157] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 31274377)^((31274377-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 31274377)^((31274377-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 31274377)^((31274377-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h186157 : (15 : ZMod 31274377)^((31274377-1)/186157)≠1 := power_ne_one [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_186157,h186157,True.intro⟩

theorem prime_2979634994299 : Nat.Prime 2979634994299 := by
  apply prime_of_checked 2979634994299 3 [2,3,3,67,79,31274377] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2979634994299)^((2979634994299-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2979634994299)^((2979634994299-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 2979634994299)^((2979634994299-1)/67)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 2979634994299)^((2979634994299-1)/79)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31274377 : (3 : ZMod 2979634994299)^((2979634994299-1)/31274377)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_67,h67,prime_79,h79,prime_31274377,h31274377,True.intro⟩

theorem prime_2333 : Nat.Prime 2333 := by
  decide +kernel

theorem prime_3559 : Nat.Prime 3559 := by
  decide +kernel

theorem prime_59809 : Nat.Prime 59809 := by
  apply prime_of_checked 59809 17 [2,2,2,2,2,3,7,89] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 59809)^((59809-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 59809)^((59809-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 59809)^((59809-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (17 : ZMod 59809)^((59809-1)/89)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_89,h89,True.intro⟩

theorem prime_2979617513539 : Nat.Prime 2979617513539 := by
  apply prime_of_checked 2979617513539 3 [2,3,2333,3559,59809] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2979617513539)^((2979617513539-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2979617513539)^((2979617513539-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2333 : (3 : ZMod 2979617513539)^((2979617513539-1)/2333)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3559 : (3 : ZMod 2979617513539)^((2979617513539-1)/3559)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59809 : (3 : ZMod 2979617513539)^((2979617513539-1)/59809)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2333,h2333,prime_3559,h3559,prime_59809,h59809,True.intro⟩

theorem prime_653 : Nat.Prime 653 := by
  decide +kernel

theorem prime_428369 : Nat.Prime 428369 := by
  apply prime_of_checked 428369 3 [2,2,2,2,41,653] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 428369)^((428369-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 428369)^((428369-1)/41)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h653 : (3 : ZMod 428369)^((428369-1)/653)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_41,h41,prime_653,h653,True.intro⟩

theorem prime_2978813770651 : Nat.Prime 2978813770651 := by
  apply prime_of_checked 2978813770651 2 [2,3,3,3,3,5,5,17,101,428369] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2978813770651)^((2978813770651-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2978813770651)^((2978813770651-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2978813770651)^((2978813770651-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2978813770651)^((2978813770651-1)/17)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 2978813770651)^((2978813770651-1)/101)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h428369 : (2 : ZMod 2978813770651)^((2978813770651-1)/428369)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_17,h17,prime_101,h101,prime_428369,h428369,True.intro⟩

theorem prime_22129 : Nat.Prime 22129 := by
  apply prime_of_checked 22129 19 [2,2,2,2,3,461] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 22129)^((22129-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 22129)^((22129-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (19 : ZMod 22129)^((22129-1)/461)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_461,h461,True.intro⟩

theorem prime_398323 : Nat.Prime 398323 := by
  apply prime_of_checked 398323 2 [2,3,3,22129] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 398323)^((398323-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 398323)^((398323-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22129 : (2 : ZMod 398323)^((398323-1)/22129)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_22129,h22129,True.intro⟩

theorem prime_2961419974561 : Nat.Prime 2961419974561 := by
  apply prime_of_checked 2961419974561 17 [2,2,2,2,2,3,3,3,5,1721,398323] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 2961419974561)^((2961419974561-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 2961419974561)^((2961419974561-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 2961419974561)^((2961419974561-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1721 : (17 : ZMod 2961419974561)^((2961419974561-1)/1721)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h398323 : (17 : ZMod 2961419974561)^((2961419974561-1)/398323)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_1721,h1721,prime_398323,h398323,True.intro⟩

theorem prime_3853 : Nat.Prime 3853 := by
  decide +kernel

theorem prime_15413 : Nat.Prime 15413 := by
  apply prime_of_checked 15413 2 [2,2,3853] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 15413)^((15413-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3853 : (2 : ZMod 15413)^((15413-1)/3853)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3853,h3853,True.intro⟩

theorem prime_19751 : Nat.Prime 19751 := by
  apply prime_of_checked 19751 7 [2,5,5,5,79] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 19751)^((19751-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 19751)^((19751-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (7 : ZMod 19751)^((19751-1)/79)≠1 := power_ne_one [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_79,h79,True.intro⟩

theorem prime_2528129 : Nat.Prime 2528129 := by
  apply prime_of_checked 2528129 3 [2,2,2,2,2,2,2,19751] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2528129)^((2528129-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19751 : (3 : ZMod 2528129)^((2528129-1)/19751)≠1 := power_ne_one [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_19751,h19751,True.intro⟩

theorem prime_2961419973053 : Nat.Prime 2961419973053 := by
  apply prime_of_checked 2961419973053 2 [2,2,19,15413,2528129] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961419973053)^((2961419973053-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2961419973053)^((2961419973053-1)/19)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15413 : (2 : ZMod 2961419973053)^((2961419973053-1)/15413)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2528129 : (2 : ZMod 2961419973053)^((2961419973053-1)/2528129)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_15413,h15413,prime_2528129,h2528129,True.intro⟩

theorem prime_1249 : Nat.Prime 1249 := by
  decide +kernel

theorem prime_619 : Nat.Prime 619 := by
  decide +kernel

theorem prime_222841 : Nat.Prime 222841 := by
  apply prime_of_checked 222841 13 [2,2,2,3,3,5,619] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 222841)^((222841-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 222841)^((222841-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 222841)^((222841-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h619 : (13 : ZMod 222841)^((222841-1)/619)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_619,h619,True.intro⟩

theorem prime_1480707135881 : Nat.Prime 1480707135881 := by
  apply prime_of_checked 1480707135881 6 [2,2,2,5,7,19,1249,222841] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 1480707135881)^((1480707135881-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1480707135881)^((1480707135881-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1480707135881)^((1480707135881-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 1480707135881)^((1480707135881-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1249 : (6 : ZMod 1480707135881)^((1480707135881-1)/1249)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h222841 : (6 : ZMod 1480707135881)^((1480707135881-1)/222841)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_19,h19,prime_1249,h1249,prime_222841,h222841,True.intro⟩

theorem prime_2961414271763 : Nat.Prime 2961414271763 := by
  apply prime_of_checked 2961414271763 2 [2,1480707135881] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961414271763)^((2961414271763-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1480707135881 : (2 : ZMod 2961414271763)^((2961414271763-1)/1480707135881)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1480707135881,h1480707135881,True.intro⟩

theorem prime_19471 : Nat.Prime 19471 := by
  apply prime_of_checked 19471 11 [2,3,5,11,59] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 19471)^((19471-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 19471)^((19471-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 19471)^((19471-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 19471)^((19471-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (11 : ZMod 19471)^((19471-1)/59)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_11,h11,prime_59,h59,True.intro⟩

theorem prime_817783 : Nat.Prime 817783 := by
  apply prime_of_checked 817783 3 [2,3,7,19471] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 817783)^((817783-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 817783)^((817783-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 817783)^((817783-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19471 : (3 : ZMod 817783)^((817783-1)/19471)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_19471,h19471,True.intro⟩

theorem prime_829 : Nat.Prime 829 := by
  decide +kernel

theorem prime_905269 : Nat.Prime 905269 := by
  apply prime_of_checked 905269 2 [2,2,3,7,13,829] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 905269)^((905269-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 905269)^((905269-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 905269)^((905269-1)/7)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 905269)^((905269-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h829 : (2 : ZMod 905269)^((905269-1)/829)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_829,h829,True.intro⟩

theorem prime_2961254394509 : Nat.Prime 2961254394509 := by
  apply prime_of_checked 2961254394509 2 [2,2,817783,905269] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961254394509)^((2961254394509-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h817783 : (2 : ZMod 2961254394509)^((2961254394509-1)/817783)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h905269 : (2 : ZMod 2961254394509)^((2961254394509-1)/905269)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_817783,h817783,prime_905269,h905269,True.intro⟩

theorem prime_14879 : Nat.Prime 14879 := by
  apply prime_of_checked 14879 7 [2,43,173] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 14879)^((14879-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 14879)^((14879-1)/43)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (7 : ZMod 14879)^((14879-1)/173)≠1 := power_ne_one [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_173,h173,True.intro⟩

theorem prime_234998927 : Nat.Prime 234998927 := by
  apply prime_of_checked 234998927 5 [2,53,149,14879] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 234998927)^((234998927-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 234998927)^((234998927-1)/53)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (5 : ZMod 234998927)^((234998927-1)/149)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14879 : (5 : ZMod 234998927)^((234998927-1)/14879)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_53,h53,prime_149,h149,prime_14879,h14879,True.intro⟩

theorem prime_246748873351 : Nat.Prime 246748873351 := by
  apply prime_of_checked 246748873351 12 [2,3,5,5,7,234998927] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (12 : ZMod 246748873351)^((246748873351-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 246748873351)^((246748873351-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 246748873351)^((246748873351-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (12 : ZMod 246748873351)^((246748873351-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h234998927 : (12 : ZMod 246748873351)^((246748873351-1)/234998927)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_7,h7,prime_234998927,h234998927,True.intro⟩

end A154258.FourthWindowPrimes
