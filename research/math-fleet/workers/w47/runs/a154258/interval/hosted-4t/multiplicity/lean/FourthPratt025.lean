import KernelPratt
import FourthPratt001
import FourthPratt024
import FourthPratt010
import FourthPratt004
import FourthPratt005
import FourthPratt022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_367949297 : Nat.Prime 367949297 := by
  apply prime_of_checked 367949297 3 [2,2,2,2,11,13,160817] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 367949297)^((367949297-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 367949297)^((367949297-1)/11)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 367949297)^((367949297-1)/13)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h160817 : (3 : ZMod 367949297)^((367949297-1)/160817)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_13,h13,prime_160817,h160817,True.intro⟩

theorem prime_2994371378987 : Nat.Prime 2994371378987 := by
  apply prime_of_checked 2994371378987 2 [2,13,313,367949297] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994371378987)^((2994371378987-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2994371378987)^((2994371378987-1)/13)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 2994371378987)^((2994371378987-1)/313)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h367949297 : (2 : ZMod 2994371378987)^((2994371378987-1)/367949297)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_313,h313,prime_367949297,h367949297,True.intro⟩

theorem prime_791324353 : Nat.Prime 791324353 := by
  apply prime_of_checked 791324353 5 [2,2,2,2,2,2,3,3,7,13,31,487] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 791324353)^((791324353-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 791324353)^((791324353-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 791324353)^((791324353-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 791324353)^((791324353-1)/13)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 791324353)^((791324353-1)/31)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h487 : (5 : ZMod 791324353)^((791324353-1)/487)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_13,h13,prime_31,h31,prime_487,h487,True.intro⟩

theorem prime_17409135767 : Nat.Prime 17409135767 := by
  apply prime_of_checked 17409135767 5 [2,11,791324353] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 17409135767)^((17409135767-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 17409135767)^((17409135767-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h791324353 : (5 : ZMod 17409135767)^((17409135767-1)/791324353)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_791324353,h791324353,True.intro⟩

theorem prime_1497185675963 : Nat.Prime 1497185675963 := by
  apply prime_of_checked 1497185675963 2 [2,43,17409135767] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1497185675963)^((1497185675963-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1497185675963)^((1497185675963-1)/43)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17409135767 : (2 : ZMod 1497185675963)^((1497185675963-1)/17409135767)≠1 := power_ne_one [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_17409135767,h17409135767,True.intro⟩

theorem prime_2994371351927 : Nat.Prime 2994371351927 := by
  apply prime_of_checked 2994371351927 5 [2,1497185675963] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2994371351927)^((2994371351927-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1497185675963 : (5 : ZMod 2994371351927)^((2994371351927-1)/1497185675963)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1497185675963,h1497185675963,True.intro⟩

theorem prime_1609 : Nat.Prime 1609 := by
  decide +kernel

theorem prime_48271 : Nat.Prime 48271 := by
  apply prime_of_checked 48271 6 [2,3,5,1609] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 48271)^((48271-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 48271)^((48271-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 48271)^((48271-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1609 : (6 : ZMod 48271)^((48271-1)/1609)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1609,h1609,True.intro⟩

theorem prime_87370511 : Nat.Prime 87370511 := by
  apply prime_of_checked 87370511 7 [2,5,181,48271] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 87370511)^((87370511-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 87370511)^((87370511-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (7 : ZMod 87370511)^((87370511-1)/181)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h48271 : (7 : ZMod 87370511)^((87370511-1)/48271)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_181,h181,prime_48271,h48271,True.intro⟩

theorem prime_23764778993 : Nat.Prime 23764778993 := by
  apply prime_of_checked 23764778993 3 [2,2,2,2,17,87370511] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 23764778993)^((23764778993-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 23764778993)^((23764778993-1)/17)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h87370511 : (3 : ZMod 23764778993)^((23764778993-1)/87370511)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_17,h17,prime_87370511,h87370511,True.intro⟩

theorem prime_2994362153119 : Nat.Prime 2994362153119 := by
  apply prime_of_checked 2994362153119 3 [2,3,3,7,23764778993] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2994362153119)^((2994362153119-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2994362153119)^((2994362153119-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2994362153119)^((2994362153119-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23764778993 : (3 : ZMod 2994362153119)^((2994362153119-1)/23764778993)≠1 := power_ne_one [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_23764778993,h23764778993,True.intro⟩

theorem prime_5227 : Nat.Prime 5227 := by
  decide +kernel

theorem prime_83701 : Nat.Prime 83701 := by
  apply prime_of_checked 83701 6 [2,2,3,3,3,5,5,31] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 83701)^((83701-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 83701)^((83701-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 83701)^((83701-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (6 : ZMod 83701)^((83701-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_31,h31,True.intro⟩

theorem prime_2992535068681 : Nat.Prime 2992535068681 := by
  apply prime_of_checked 2992535068681 17 [2,2,2,3,3,5,19,5227,83701] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 2992535068681)^((2992535068681-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 2992535068681)^((2992535068681-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 2992535068681)^((2992535068681-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 2992535068681)^((2992535068681-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5227 : (17 : ZMod 2992535068681)^((2992535068681-1)/5227)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83701 : (17 : ZMod 2992535068681)^((2992535068681-1)/83701)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_19,h19,prime_5227,h5227,prime_83701,h83701,True.intro⟩

theorem prime_12841 : Nat.Prime 12841 := by
  apply prime_of_checked 12841 21 [2,2,2,3,5,107] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (21 : ZMod 12841)^((12841-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 12841)^((12841-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (21 : ZMod 12841)^((12841-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (21 : ZMod 12841)^((12841-1)/107)≠1 := power_ne_one [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_107,h107,True.intro⟩

theorem prime_2311381 : Nat.Prime 2311381 := by
  apply prime_of_checked 2311381 2 [2,2,3,3,5,12841] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2311381)^((2311381-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2311381)^((2311381-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2311381)^((2311381-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12841 : (2 : ZMod 2311381)^((2311381-1)/12841)≠1 := power_ne_one [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_12841,h12841,True.intro⟩

theorem prime_1664194321 : Nat.Prime 1664194321 := by
  apply prime_of_checked 1664194321 19 [2,2,2,2,3,3,5,2311381] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 1664194321)^((1664194321-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 1664194321)^((1664194321-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 1664194321)^((1664194321-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2311381 : (19 : ZMod 1664194321)^((1664194321-1)/2311381)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_2311381,h2311381,True.intro⟩

theorem prime_2992221389159 : Nat.Prime 2992221389159 := by
  apply prime_of_checked 2992221389159 7 [2,29,31,1664194321] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2992221389159)^((2992221389159-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 2992221389159)^((2992221389159-1)/29)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 2992221389159)^((2992221389159-1)/31)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1664194321 : (7 : ZMod 2992221389159)^((2992221389159-1)/1664194321)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_31,h31,prime_1664194321,h1664194321,True.intro⟩

theorem prime_269 : Nat.Prime 269 := by
  decide +kernel

theorem prime_104077177 : Nat.Prime 104077177 := by
  apply prime_of_checked 104077177 5 [2,2,2,3,7,7,7,47,269] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 104077177)^((104077177-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 104077177)^((104077177-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 104077177)^((104077177-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 104077177)^((104077177-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (5 : ZMod 104077177)^((104077177-1)/269)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_7,h7,prime_47,h47,prime_269,h269,True.intro⟩

theorem prime_2992218838751 : Nat.Prime 2992218838751 := by
  apply prime_of_checked 2992218838751 7 [2,5,5,5,5,23,104077177] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2992218838751)^((2992218838751-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2992218838751)^((2992218838751-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 2992218838751)^((2992218838751-1)/23)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h104077177 : (7 : ZMod 2992218838751)^((2992218838751-1)/104077177)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_5,h5,prime_23,h23,prime_104077177,h104077177,True.intro⟩

theorem prime_10909 : Nat.Prime 10909 := by
  apply prime_of_checked 10909 2 [2,2,3,3,3,101] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10909)^((10909-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10909)^((10909-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 10909)^((10909-1)/101)≠1 := power_ne_one [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_101,h101,True.intro⟩

theorem prime_56671 : Nat.Prime 56671 := by
  apply prime_of_checked 56671 3 [2,3,5,1889] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 56671)^((56671-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 56671)^((56671-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 56671)^((56671-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (3 : ZMod 56671)^((56671-1)/1889)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1889,h1889,True.intro⟩

theorem prime_68571911 : Nat.Prime 68571911 := by
  apply prime_of_checked 68571911 7 [2,5,11,11,56671] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 68571911)^((68571911-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 68571911)^((68571911-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 68571911)^((68571911-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h56671 : (7 : ZMod 68571911)^((68571911-1)/56671)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_11,h11,prime_56671,h56671,True.intro⟩

theorem prime_1496101954199 : Nat.Prime 1496101954199 := by
  apply prime_of_checked 1496101954199 13 [2,10909,68571911] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 1496101954199)^((1496101954199-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10909 : (13 : ZMod 1496101954199)^((1496101954199-1)/10909)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h68571911 : (13 : ZMod 1496101954199)^((1496101954199-1)/68571911)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_10909,h10909,prime_68571911,h68571911,True.intro⟩

theorem prime_2992203908399 : Nat.Prime 2992203908399 := by
  apply prime_of_checked 2992203908399 17 [2,1496101954199] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 2992203908399)^((2992203908399-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1496101954199 : (17 : ZMod 2992203908399)^((2992203908399-1)/1496101954199)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1496101954199,h1496101954199,True.intro⟩

theorem prime_21107 : Nat.Prime 21107 := by
  apply prime_of_checked 21107 2 [2,61,173] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 21107)^((21107-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 21107)^((21107-1)/61)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 21107)^((21107-1)/173)≠1 := power_ne_one [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_61,h61,prime_173,h173,True.intro⟩

theorem prime_433 : Nat.Prime 433 := by
  decide +kernel

theorem prime_53693 : Nat.Prime 53693 := by
  apply prime_of_checked 53693 2 [2,2,31,433] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 53693)^((53693-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 53693)^((53693-1)/31)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h433 : (2 : ZMod 53693)^((53693-1)/433)≠1 := power_ne_one [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_31,h31,prime_433,h433,True.intro⟩

theorem prime_5906231 : Nat.Prime 5906231 := by
  apply prime_of_checked 5906231 7 [2,5,11,53693] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 5906231)^((5906231-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5906231)^((5906231-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 5906231)^((5906231-1)/11)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53693 : (7 : ZMod 5906231)^((5906231-1)/53693)≠1 := power_ne_one [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_53693,h53693,True.intro⟩

theorem prime_35437387 : Nat.Prime 35437387 := by
  apply prime_of_checked 35437387 2 [2,3,5906231] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 35437387)^((35437387-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 35437387)^((35437387-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5906231 : (2 : ZMod 35437387)^((35437387-1)/5906231)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5906231,h5906231,True.intro⟩

theorem prime_1495953854819 : Nat.Prime 1495953854819 := by
  apply prime_of_checked 1495953854819 2 [2,21107,35437387] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1495953854819)^((1495953854819-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21107 : (2 : ZMod 1495953854819)^((1495953854819-1)/21107)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h35437387 : (2 : ZMod 1495953854819)^((1495953854819-1)/35437387)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_21107,h21107,prime_35437387,h35437387,True.intro⟩

theorem prime_2991907709639 : Nat.Prime 2991907709639 := by
  apply prime_of_checked 2991907709639 7 [2,1495953854819] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2991907709639)^((2991907709639-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1495953854819 : (7 : ZMod 2991907709639)^((2991907709639-1)/1495953854819)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1495953854819,h1495953854819,True.intro⟩

theorem prime_41011 : Nat.Prime 41011 := by
  apply prime_of_checked 41011 2 [2,3,5,1367] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 41011)^((41011-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 41011)^((41011-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 41011)^((41011-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1367 : (2 : ZMod 41011)^((41011-1)/1367)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1367,h1367,True.intro⟩

theorem prime_827 : Nat.Prime 827 := by
  decide +kernel

end A154258.FourthWindowPrimes
