import KernelPratt
import FourthPratt001
import FourthPratt021
import FourthPratt018
import FourthPratt005
import FourthPratt006
import FourthPratt009
import FourthPratt004
import FourthPratt015
import FourthPratt010
import FourthPratt003
import FourthPratt012
import FourthPratt008
import FourthPratt011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_130843567 : Nat.Prime 130843567 := by
  apply prime_of_checked 130843567 6 [2,3,3,3,7,346147] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 130843567)^((130843567-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 130843567)^((130843567-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 130843567)^((130843567-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h346147 : (6 : ZMod 130843567)^((130843567-1)/346147)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_346147,h346147,True.intro⟩

theorem prime_1499990652089 : Nat.Prime 1499990652089 := by
  apply prime_of_checked 1499990652089 3 [2,2,2,1433,130843567] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1499990652089)^((1499990652089-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1433 : (3 : ZMod 1499990652089)^((1499990652089-1)/1433)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h130843567 : (3 : ZMod 1499990652089)^((1499990652089-1)/130843567)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1433,h1433,prime_130843567,h130843567,True.intro⟩

theorem prime_2999981304179 : Nat.Prime 2999981304179 := by
  apply prime_of_checked 2999981304179 2 [2,1499990652089] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999981304179)^((2999981304179-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499990652089 : (2 : ZMod 2999981304179)^((2999981304179-1)/1499990652089)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499990652089,h1499990652089,True.intro⟩

theorem prime_628819 : Nat.Prime 628819 := by
  apply prime_of_checked 628819 2 [2,3,104803] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 628819)^((628819-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 628819)^((628819-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h104803 : (2 : ZMod 628819)^((628819-1)/104803)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_104803,h104803,True.intro⟩

theorem prime_2999975973391 : Nat.Prime 2999975973391 := by
  apply prime_of_checked 2999975973391 3 [2,3,3,5,11,61,79,628819] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999975973391)^((2999975973391-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999975973391)^((2999975973391-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2999975973391)^((2999975973391-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2999975973391)^((2999975973391-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 2999975973391)^((2999975973391-1)/61)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 2999975973391)^((2999975973391-1)/79)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h628819 : (3 : ZMod 2999975973391)^((2999975973391-1)/628819)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_11,h11,prime_61,h61,prime_79,h79,prime_628819,h628819,True.intro⟩

theorem prime_9829 : Nat.Prime 9829 := by
  decide +kernel

theorem prime_1120507 : Nat.Prime 1120507 := by
  apply prime_of_checked 1120507 2 [2,3,19,9829] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1120507)^((1120507-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1120507)^((1120507-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1120507)^((1120507-1)/19)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9829 : (2 : ZMod 1120507)^((1120507-1)/9829)≠1 := power_ne_one [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_9829,h9829,True.intro⟩

theorem prime_2999975970367 : Nat.Prime 2999975970367 := by
  apply prime_of_checked 2999975970367 5 [2,3,3,23,29,223,1120507] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999975970367)^((2999975970367-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999975970367)^((2999975970367-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 2999975970367)^((2999975970367-1)/23)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 2999975970367)^((2999975970367-1)/29)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (5 : ZMod 2999975970367)^((2999975970367-1)/223)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1120507 : (5 : ZMod 2999975970367)^((2999975970367-1)/1120507)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_23,h23,prime_29,h29,prime_223,h223,prime_1120507,h1120507,True.intro⟩

theorem prime_6491 : Nat.Prime 6491 := by
  decide +kernel

theorem prime_12983 : Nat.Prime 12983 := by
  apply prime_of_checked 12983 5 [2,6491] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 12983)^((12983-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6491 : (5 : ZMod 12983)^((12983-1)/6491)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6491,h6491,True.intro⟩

theorem prime_3329 : Nat.Prime 3329 := by
  decide +kernel

theorem prime_26633 : Nat.Prime 26633 := by
  apply prime_of_checked 26633 3 [2,2,2,3329] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 26633)^((26633-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3329 : (3 : ZMod 26633)^((26633-1)/3329)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3329,h3329,True.intro⟩

theorem prime_159799 : Nat.Prime 159799 := by
  apply prime_of_checked 159799 3 [2,3,26633] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 159799)^((159799-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 159799)^((159799-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26633 : (3 : ZMod 159799)^((159799-1)/26633)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_26633,h26633,True.intro⟩

theorem prime_2999973422983 : Nat.Prime 2999973422983 := by
  apply prime_of_checked 2999973422983 3 [2,3,241,12983,159799] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999973422983)^((2999973422983-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999973422983)^((2999973422983-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h241 : (3 : ZMod 2999973422983)^((2999973422983-1)/241)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12983 : (3 : ZMod 2999973422983)^((2999973422983-1)/12983)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h159799 : (3 : ZMod 2999973422983)^((2999973422983-1)/159799)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_241,h241,prime_12983,h12983,prime_159799,h159799,True.intro⟩

theorem prime_349645031 : Nat.Prime 349645031 := by
  apply prime_of_checked 349645031 13 [2,5,7,19,151,1741] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 349645031)^((349645031-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 349645031)^((349645031-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 349645031)^((349645031-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 349645031)^((349645031-1)/19)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (13 : ZMod 349645031)^((349645031-1)/151)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (13 : ZMod 349645031)^((349645031-1)/1741)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_19,h19,prime_151,h151,prime_1741,h1741,True.intro⟩

theorem prime_2999954365981 : Nat.Prime 2999954365981 := by
  apply prime_of_checked 2999954365981 2 [2,2,3,5,11,13,349645031] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999954365981)^((2999954365981-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999954365981)^((2999954365981-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999954365981)^((2999954365981-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2999954365981)^((2999954365981-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999954365981)^((2999954365981-1)/13)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h349645031 : (2 : ZMod 2999954365981)^((2999954365981-1)/349645031)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_11,h11,prime_13,h13,prime_349645031,h349645031,True.intro⟩

theorem prime_1889 : Nat.Prime 1889 := by
  decide +kernel

theorem prime_18199 : Nat.Prime 18199 := by
  apply prime_of_checked 18199 11 [2,3,3,3,337] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 18199)^((18199-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 18199)^((18199-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (11 : ZMod 18199)^((18199-1)/337)≠1 := power_ne_one [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_337,h337,True.intro⟩

theorem prime_132343129 : Nat.Prime 132343129 := by
  apply prime_of_checked 132343129 11 [2,2,2,3,3,101,18199] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 132343129)^((132343129-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 132343129)^((132343129-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (11 : ZMod 132343129)^((132343129-1)/101)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18199 : (11 : ZMod 132343129)^((132343129-1)/18199)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_101,h101,prime_18199,h18199,True.intro⟩

theorem prime_2999954048173 : Nat.Prime 2999954048173 := by
  apply prime_of_checked 2999954048173 5 [2,2,3,1889,132343129] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999954048173)^((2999954048173-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999954048173)^((2999954048173-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (5 : ZMod 2999954048173)^((2999954048173-1)/1889)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h132343129 : (5 : ZMod 2999954048173)^((2999954048173-1)/132343129)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1889,h1889,prime_132343129,h132343129,True.intro⟩

theorem prime_3163 : Nat.Prime 3163 := by
  decide +kernel

theorem prime_10133 : Nat.Prime 10133 := by
  apply prime_of_checked 10133 2 [2,2,17,149] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10133)^((10133-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 10133)^((10133-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 10133)^((10133-1)/149)≠1 := power_ne_one [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_17,h17,prime_149,h149,True.intro⟩

theorem prime_384608149 : Nat.Prime 384608149 := by
  apply prime_of_checked 384608149 2 [2,2,3,3163,10133] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 384608149)^((384608149-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 384608149)^((384608149-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3163 : (2 : ZMod 384608149)^((384608149-1)/3163)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10133 : (2 : ZMod 384608149)^((384608149-1)/10133)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3163,h3163,prime_10133,h10133,True.intro⟩

theorem prime_38460814901 : Nat.Prime 38460814901 := by
  apply prime_of_checked 38460814901 2 [2,2,5,5,384608149] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 38460814901)^((38460814901-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 38460814901)^((38460814901-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h384608149 : (2 : ZMod 38460814901)^((38460814901-1)/384608149)≠1 := power_ne_one [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_384608149,h384608149,True.intro⟩

theorem prime_2999943562279 : Nat.Prime 2999943562279 := by
  apply prime_of_checked 2999943562279 15 [2,3,13,38460814901] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 2999943562279)^((2999943562279-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 2999943562279)^((2999943562279-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (15 : ZMod 2999943562279)^((2999943562279-1)/13)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h38460814901 : (15 : ZMod 2999943562279)^((2999943562279-1)/38460814901)≠1 := power_ne_one [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_38460814901,h38460814901,True.intro⟩

theorem prime_15889 : Nat.Prime 15889 := by
  apply prime_of_checked 15889 21 [2,2,2,2,3,331] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (21 : ZMod 15889)^((15889-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 15889)^((15889-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (21 : ZMod 15889)^((15889-1)/331)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_331,h331,True.intro⟩

theorem prime_136027 : Nat.Prime 136027 := by
  apply prime_of_checked 136027 2 [2,3,3,3,11,229] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 136027)^((136027-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 136027)^((136027-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 136027)^((136027-1)/11)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 136027)^((136027-1)/229)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_11,h11,prime_229,h229,True.intro⟩

theorem prime_1499965104083 : Nat.Prime 1499965104083 := by
  apply prime_of_checked 1499965104083 2 [2,347,15889,136027] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1499965104083)^((1499965104083-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (2 : ZMod 1499965104083)^((1499965104083-1)/347)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15889 : (2 : ZMod 1499965104083)^((1499965104083-1)/15889)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h136027 : (2 : ZMod 1499965104083)^((1499965104083-1)/136027)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_347,h347,prime_15889,h15889,prime_136027,h136027,True.intro⟩

theorem prime_2999930208167 : Nat.Prime 2999930208167 := by
  apply prime_of_checked 2999930208167 5 [2,1499965104083] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999930208167)^((2999930208167-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499965104083 : (5 : ZMod 2999930208167)^((2999930208167-1)/1499965104083)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499965104083,h1499965104083,True.intro⟩

theorem prime_2999852031829 : Nat.Prime 2999852031829 := by
  apply prime_of_checked 2999852031829 2 [2,2,3,59,71,229,421,619] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999852031829)^((2999852031829-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999852031829)^((2999852031829-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999852031829)^((2999852031829-1)/59)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2999852031829)^((2999852031829-1)/71)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 2999852031829)^((2999852031829-1)/229)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h421 : (2 : ZMod 2999852031829)^((2999852031829-1)/421)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h619 : (2 : ZMod 2999852031829)^((2999852031829-1)/619)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_59,h59,prime_71,h71,prime_229,h229,prime_421,h421,prime_619,h619,True.intro⟩

theorem prime_919 : Nat.Prime 919 := by
  decide +kernel

theorem prime_1583 : Nat.Prime 1583 := by
  decide +kernel

theorem prime_2999834551067 : Nat.Prime 2999834551067 := by
  apply prime_of_checked 2999834551067 2 [2,31,79,421,919,1583] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999834551067)^((2999834551067-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2999834551067)^((2999834551067-1)/31)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 2999834551067)^((2999834551067-1)/79)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (2 : ZMod 2999834551067)^((2999834551067-1)/421)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h919 : (2 : ZMod 2999834551067)^((2999834551067-1)/919)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1583 : (2 : ZMod 2999834551067)^((2999834551067-1)/1583)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_79,h79,prime_421,h421,prime_919,h919,prime_1583,h1583,True.intro⟩

theorem prime_2113 : Nat.Prime 2113 := by
  decide +kernel

end A154258.FourthWindowPrimes
