import KernelPratt
import FourthPratt001
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_11111111131 : Nat.Prime 11111111131 := by
  apply prime_of_checked 11111111131 3 [2,3,5,7,7,7,1079797] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 11111111131)^((11111111131-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11111111131)^((11111111131-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 11111111131)^((11111111131-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 11111111131)^((11111111131-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1079797 : (3 : ZMod 11111111131)^((11111111131-1)/1079797)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_7,h7,prime_7,h7,prime_1079797,h1079797,True.intro⟩

theorem prime_3000000005371 : Nat.Prime 3000000005371 := by
  apply prime_of_checked 3000000005371 3 [2,3,3,3,5,11111111131] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000005371)^((3000000005371-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000000005371)^((3000000005371-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000000005371)^((3000000005371-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11111111131 : (3 : ZMod 3000000005371)^((3000000005371-1)/11111111131)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_11111111131,h11111111131,True.intro⟩

theorem prime_577 : Nat.Prime 577 := by
  decide +kernel

theorem prime_5303 : Nat.Prime 5303 := by
  decide +kernel

theorem prime_10607 : Nat.Prime 10607 := by
  apply prime_of_checked 10607 5 [2,5303] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 10607)^((10607-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5303 : (5 : ZMod 10607)^((10607-1)/5303)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5303,h5303,True.intro⟩

theorem prime_784919 : Nat.Prime 784919 := by
  apply prime_of_checked 784919 7 [2,37,10607] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 784919)^((784919-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 784919)^((784919-1)/37)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10607 : (7 : ZMod 784919)^((784919-1)/10607)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_10607,h10607,True.intro⟩

theorem prime_1569839 : Nat.Prime 1569839 := by
  apply prime_of_checked 1569839 13 [2,784919] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 1569839)^((1569839-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h784919 : (13 : ZMod 1569839)^((1569839-1)/784919)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_784919,h784919,True.intro⟩

theorem prime_3000000005137 : Nat.Prime 3000000005137 := by
  apply prime_of_checked 3000000005137 5 [2,2,2,2,3,3,23,577,1569839] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000005137)^((3000000005137-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000005137)^((3000000005137-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 3000000005137)^((3000000005137-1)/23)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h577 : (5 : ZMod 3000000005137)^((3000000005137-1)/577)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1569839 : (5 : ZMod 3000000005137)^((3000000005137-1)/1569839)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_23,h23,prime_577,h577,prime_1569839,h1569839,True.intro⟩

theorem prime_1109 : Nat.Prime 1109 := by
  decide +kernel

theorem prime_1847 : Nat.Prime 1847 := by
  decide +kernel

theorem prime_11083 : Nat.Prime 11083 := by
  apply prime_of_checked 11083 2 [2,3,1847] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11083)^((11083-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11083)^((11083-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1847 : (2 : ZMod 11083)^((11083-1)/1847)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1847,h1847,True.intro⟩

theorem prime_2393929 : Nat.Prime 2393929 := by
  apply prime_of_checked 2393929 7 [2,2,2,3,3,3,11083] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2393929)^((2393929-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2393929)^((2393929-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11083 : (7 : ZMod 2393929)^((2393929-1)/11083)≠1 := power_ne_one [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_11083,h11083,True.intro⟩

theorem prime_3000000004931 : Nat.Prime 3000000004931 := by
  apply prime_of_checked 3000000004931 10 [2,5,113,1109,2393929] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 3000000004931)^((3000000004931-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 3000000004931)^((3000000004931-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (10 : ZMod 3000000004931)^((3000000004931-1)/113)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1109 : (10 : ZMod 3000000004931)^((3000000004931-1)/1109)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2393929 : (10 : ZMod 3000000004931)^((3000000004931-1)/2393929)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_113,h113,prime_1109,h1109,prime_2393929,h2393929,True.intro⟩

theorem prime_2153 : Nat.Prime 2153 := by
  decide +kernel

theorem prime_149 : Nat.Prime 149 := by
  decide +kernel

theorem prime_1093 : Nat.Prime 1093 := by
  decide +kernel

theorem prime_22474267 : Nat.Prime 22474267 := by
  apply prime_of_checked 22474267 2 [2,3,23,149,1093] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 22474267)^((22474267-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 22474267)^((22474267-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true,true,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 22474267)^((22474267-1)/23)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 22474267)^((22474267-1)/149)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1093 : (2 : ZMod 22474267)^((22474267-1)/1093)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_149,h149,prime_1093,h1093,True.intro⟩

theorem prime_3000000004763 : Nat.Prime 3000000004763 := by
  apply prime_of_checked 3000000004763 2 [2,31,2153,22474267] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000004763)^((3000000004763-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 3000000004763)^((3000000004763-1)/31)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2153 : (2 : ZMod 3000000004763)^((3000000004763-1)/2153)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22474267 : (2 : ZMod 3000000004763)^((3000000004763-1)/22474267)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_2153,h2153,prime_22474267,h22474267,True.intro⟩

theorem prime_4447 : Nat.Prime 4447 := by
  decide +kernel

theorem prime_17789 : Nat.Prime 17789 := by
  apply prime_of_checked 17789 2 [2,2,4447] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17789)^((17789-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4447 : (2 : ZMod 17789)^((17789-1)/4447)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_4447,h4447,True.intro⟩

theorem prime_89 : Nat.Prime 89 := by
  decide +kernel

theorem prime_48239 : Nat.Prime 48239 := by
  apply prime_of_checked 48239 7 [2,89,271] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 48239)^((48239-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (7 : ZMod 48239)^((48239-1)/89)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (7 : ZMod 48239)^((48239-1)/271)≠1 := power_ne_one [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_89,h89,prime_271,h271,True.intro⟩

theorem prime_3000000004217 : Nat.Prime 3000000004217 := by
  apply prime_of_checked 3000000004217 3 [2,2,2,19,23,17789,48239] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000004217)^((3000000004217-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 3000000004217)^((3000000004217-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 3000000004217)^((3000000004217-1)/23)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17789 : (3 : ZMod 3000000004217)^((3000000004217-1)/17789)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h48239 : (3 : ZMod 3000000004217)^((3000000004217-1)/48239)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_23,h23,prime_17789,h17789,prime_48239,h48239,True.intro⟩

theorem prime_83 : Nat.Prime 83 := by
  decide +kernel

theorem prime_197 : Nat.Prime 197 := by
  decide +kernel

theorem prime_8609 : Nat.Prime 8609 := by
  decide +kernel

theorem prime_20351677 : Nat.Prime 20351677 := by
  apply prime_of_checked 20351677 2 [2,2,3,197,8609] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20351677)^((20351677-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 20351677)^((20351677-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 20351677)^((20351677-1)/197)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8609 : (2 : ZMod 20351677)^((20351677-1)/8609)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_197,h197,prime_8609,h8609,True.intro⟩

theorem prime_3012048197 : Nat.Prime 3012048197 := by
  apply prime_of_checked 3012048197 2 [2,2,37,20351677] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3012048197)^((3012048197-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 3012048197)^((3012048197-1)/37)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20351677 : (2 : ZMod 3012048197)^((3012048197-1)/20351677)≠1 := power_ne_one [false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_37,h37,prime_20351677,h20351677,True.intro⟩

theorem prime_3000000004213 : Nat.Prime 3000000004213 := by
  apply prime_of_checked 3000000004213 5 [2,2,3,83,3012048197] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000004213)^((3000000004213-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000004213)^((3000000004213-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 3000000004213)^((3000000004213-1)/83)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3012048197 : (5 : ZMod 3000000004213)^((3000000004213-1)/3012048197)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_83,h83,prime_3012048197,h3012048197,True.intro⟩

theorem prime_557 : Nat.Prime 557 := by
  decide +kernel

theorem prime_257 : Nat.Prime 257 := by
  decide +kernel

theorem prime_379 : Nat.Prime 379 := by
  decide +kernel

theorem prime_42078097 : Nat.Prime 42078097 := by
  apply prime_of_checked 42078097 7 [2,2,2,2,3,3,3,257,379] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 42078097)^((42078097-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 42078097)^((42078097-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (7 : ZMod 42078097)^((42078097-1)/257)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (7 : ZMod 42078097)^((42078097-1)/379)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_257,h257,prime_379,h379,True.intro⟩

theorem prime_3000000003713 : Nat.Prime 3000000003713 := by
  apply prime_of_checked 3000000003713 3 [2,2,2,2,2,2,2,557,42078097] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000003713)^((3000000003713-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (3 : ZMod 3000000003713)^((3000000003713-1)/557)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h42078097 : (3 : ZMod 3000000003713)^((3000000003713-1)/42078097)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_557,h557,prime_42078097,h42078097,True.intro⟩

theorem prime_443 : Nat.Prime 443 := by
  decide +kernel

theorem prime_503 : Nat.Prime 503 := by
  decide +kernel

theorem prime_10061 : Nat.Prime 10061 := by
  apply prime_of_checked 10061 3 [2,2,5,503] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 10061)^((10061-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 10061)^((10061-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h503 : (3 : ZMod 10061)^((10061-1)/503)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_503,h503,True.intro⟩

theorem prime_20123 : Nat.Prime 20123 := by
  apply prime_of_checked 20123 2 [2,10061] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20123)^((20123-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10061 : (2 : ZMod 20123)^((20123-1)/10061)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_10061,h10061,True.intro⟩

theorem prime_120739 : Nat.Prime 120739 := by
  apply prime_of_checked 120739 2 [2,3,20123] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 120739)^((120739-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 120739)^((120739-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20123 : (2 : ZMod 120739)^((120739-1)/20123)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_20123,h20123,True.intro⟩

theorem prime_250000000099 : Nat.Prime 250000000099 := by
  apply prime_of_checked 250000000099 3 [2,3,19,41,443,120739] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 250000000099)^((250000000099-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 250000000099)^((250000000099-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 250000000099)^((250000000099-1)/19)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 250000000099)^((250000000099-1)/41)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h443 : (3 : ZMod 250000000099)^((250000000099-1)/443)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h120739 : (3 : ZMod 250000000099)^((250000000099-1)/120739)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_41,h41,prime_443,h443,prime_120739,h120739,True.intro⟩

theorem prime_3000000001189 : Nat.Prime 3000000001189 := by
  apply prime_of_checked 3000000001189 2 [2,2,3,250000000099] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000001189)^((3000000001189-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000001189)^((3000000001189-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h250000000099 : (2 : ZMod 3000000001189)^((3000000001189-1)/250000000099)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_250000000099,h250000000099,True.intro⟩

theorem prime_53 : Nat.Prime 53 := by
  decide +kernel

theorem prime_643 : Nat.Prime 643 := by
  decide +kernel

theorem prime_9967 : Nat.Prime 9967 := by
  decide +kernel

theorem prime_39869 : Nat.Prime 39869 := by
  apply prime_of_checked 39869 2 [2,2,9967] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 39869)^((39869-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9967 : (2 : ZMod 39869)^((39869-1)/9967)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_9967,h9967,True.intro⟩

theorem prime_374999999677 : Nat.Prime 374999999677 := by
  apply prime_of_checked 374999999677 2 [2,2,3,23,53,643,39869] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 374999999677)^((374999999677-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 374999999677)^((374999999677-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 374999999677)^((374999999677-1)/23)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 374999999677)^((374999999677-1)/53)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 374999999677)^((374999999677-1)/643)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39869 : (2 : ZMod 374999999677)^((374999999677-1)/39869)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_23,h23,prime_53,h53,prime_643,h643,prime_39869,h39869,True.intro⟩

theorem prime_1499999998709 : Nat.Prime 1499999998709 := by
  apply prime_of_checked 1499999998709 2 [2,2,374999999677] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1499999998709)^((1499999998709-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h374999999677 : (2 : ZMod 1499999998709)^((1499999998709-1)/374999999677)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_374999999677,h374999999677,True.intro⟩

theorem prime_2999999997419 : Nat.Prime 2999999997419 := by
  apply prime_of_checked 2999999997419 2 [2,1499999998709] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999997419)^((2999999997419-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499999998709 : (2 : ZMod 2999999997419)^((2999999997419-1)/1499999998709)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499999998709,h1499999998709,True.intro⟩

theorem prime_283 : Nat.Prime 283 := by
  decide +kernel

theorem prime_491 : Nat.Prime 491 := by
  decide +kernel

theorem prime_12451 : Nat.Prime 12451 := by
  apply prime_of_checked 12451 3 [2,3,5,5,83] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 12451)^((12451-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 12451)^((12451-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 12451)^((12451-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 12451)^((12451-1)/83)≠1 := power_ne_one [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_83,h83,True.intro⟩

end A154258.FourthWindowPrimes
