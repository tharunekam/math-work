import KernelPratt
import FourthPratt001

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999686373881 : Nat.Prime 2999686373881 := by
  apply prime_of_checked 2999686373881 13 [2,2,2,3,5,7,17,210062071] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999686373881)^((2999686373881-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999686373881)^((2999686373881-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 2999686373881)^((2999686373881-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 2999686373881)^((2999686373881-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 2999686373881)^((2999686373881-1)/17)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h210062071 : (13 : ZMod 2999686373881)^((2999686373881-1)/210062071)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_17,h17,prime_210062071,h210062071,True.intro⟩

theorem prime_73 : Nat.Prime 73 := by
  decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  decide +kernel

theorem prime_162601 : Nat.Prime 162601 := by
  apply prime_of_checked 162601 7 [2,2,2,3,5,5,271] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 162601)^((162601-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 162601)^((162601-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 162601)^((162601-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h271 : (7 : ZMod 162601)^((162601-1)/271)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_271,h271,True.intro⟩

theorem prime_2998163741579 : Nat.Prime 2998163741579 := by
  apply prime_of_checked 2998163741579 6 [2,17,17,19,23,73,162601] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2998163741579)^((2998163741579-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 2998163741579)^((2998163741579-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 2998163741579)^((2998163741579-1)/19)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 2998163741579)^((2998163741579-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (6 : ZMod 2998163741579)^((2998163741579-1)/73)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h162601 : (6 : ZMod 2998163741579)^((2998163741579-1)/162601)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_17,h17,prime_19,h19,prime_23,h23,prime_73,h73,prime_162601,h162601,True.intro⟩

theorem prime_239 : Nat.Prime 239 := by
  decide +kernel

theorem prime_6947 : Nat.Prime 6947 := by
  decide +kernel

theorem prime_6641333 : Nat.Prime 6641333 := by
  apply prime_of_checked 6641333 2 [2,2,239,6947] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6641333)^((6641333-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 6641333)^((6641333-1)/239)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6947 : (2 : ZMod 6641333)^((6641333-1)/6947)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_239,h239,prime_6947,h6947,True.intro⟩

theorem prime_136280153161 : Nat.Prime 136280153161 := by
  apply prime_of_checked 136280153161 35 [2,2,2,3,3,3,5,19,6641333] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (35 : ZMod 136280153161)^((136280153161-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (35 : ZMod 136280153161)^((136280153161-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (35 : ZMod 136280153161)^((136280153161-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (35 : ZMod 136280153161)^((136280153161-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6641333 : (35 : ZMod 136280153161)^((136280153161-1)/6641333)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_19,h19,prime_6641333,h6641333,True.intro⟩

theorem prime_2998163369543 : Nat.Prime 2998163369543 := by
  apply prime_of_checked 2998163369543 5 [2,11,136280153161] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2998163369543)^((2998163369543-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2998163369543)^((2998163369543-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h136280153161 : (5 : ZMod 2998163369543)^((2998163369543-1)/136280153161)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_136280153161,h136280153161,True.intro⟩

theorem prime_1171 : Nat.Prime 1171 := by
  decide +kernel

theorem prime_7517 : Nat.Prime 7517 := by
  decide +kernel

theorem prime_68130630181 : Nat.Prime 68130630181 := by
  apply prime_of_checked 68130630181 2 [2,2,3,3,5,43,1171,7517] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 68130630181)^((68130630181-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 68130630181)^((68130630181-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 68130630181)^((68130630181-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 68130630181)^((68130630181-1)/43)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1171 : (2 : ZMod 68130630181)^((68130630181-1)/1171)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7517 : (2 : ZMod 68130630181)^((68130630181-1)/7517)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_43,h43,prime_1171,h1171,prime_7517,h7517,True.intro⟩

theorem prime_1498873863983 : Nat.Prime 1498873863983 := by
  apply prime_of_checked 1498873863983 5 [2,11,68130630181] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1498873863983)^((1498873863983-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 1498873863983)^((1498873863983-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h68130630181 : (5 : ZMod 1498873863983)^((1498873863983-1)/68130630181)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_68130630181,h68130630181,True.intro⟩

theorem prime_2997747727967 : Nat.Prime 2997747727967 := by
  apply prime_of_checked 2997747727967 5 [2,1498873863983] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2997747727967)^((2997747727967-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1498873863983 : (5 : ZMod 2997747727967)^((2997747727967-1)/1498873863983)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1498873863983,h1498873863983,True.intro⟩

theorem prime_68311 : Nat.Prime 68311 := by
  apply prime_of_checked 68311 6 [2,3,3,3,5,11,23] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 68311)^((68311-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 68311)^((68311-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 68311)^((68311-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 68311)^((68311-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 68311)^((68311-1)/23)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_11,h11,prime_23,h23,True.intro⟩

theorem prime_2732441 : Nat.Prime 2732441 := by
  apply prime_of_checked 2732441 3 [2,2,2,5,68311] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2732441)^((2732441-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2732441)^((2732441-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h68311 : (3 : ZMod 2732441)^((2732441-1)/68311)≠1 := power_ne_one [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_68311,h68311,True.intro⟩

theorem prime_2995192526561 : Nat.Prime 2995192526561 := by
  apply prime_of_checked 2995192526561 3 [2,2,2,2,2,5,13,17,31,2732441] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2995192526561)^((2995192526561-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2995192526561)^((2995192526561-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2995192526561)^((2995192526561-1)/13)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2995192526561)^((2995192526561-1)/17)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2995192526561)^((2995192526561-1)/31)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2732441 : (3 : ZMod 2995192526561)^((2995192526561-1)/2732441)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_13,h13,prime_17,h17,prime_31,h31,prime_2732441,h2732441,True.intro⟩

theorem prime_67 : Nat.Prime 67 := by
  decide +kernel

theorem prime_75979 : Nat.Prime 75979 := by
  apply prime_of_checked 75979 2 [2,3,3,3,3,7,67] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 75979)^((75979-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 75979)^((75979-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 75979)^((75979-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 75979)^((75979-1)/67)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_67,h67,True.intro⟩

theorem prime_328511 : Nat.Prime 328511 := by
  apply prime_of_checked 328511 17 [2,5,7,13,19,19] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 328511)^((328511-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 328511)^((328511-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 328511)^((328511-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 328511)^((328511-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 328511)^((328511-1)/19)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_13,h13,prime_19,h19,prime_19,h19,True.intro⟩

theorem prime_2995192472281 : Nat.Prime 2995192472281 := by
  apply prime_of_checked 2995192472281 19 [2,2,2,3,5,75979,328511] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 2995192472281)^((2995192472281-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 2995192472281)^((2995192472281-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 2995192472281)^((2995192472281-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h75979 : (19 : ZMod 2995192472281)^((2995192472281-1)/75979)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h328511 : (19 : ZMod 2995192472281)^((2995192472281-1)/328511)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_75979,h75979,prime_328511,h328511,True.intro⟩

theorem prime_97 : Nat.Prime 97 := by
  decide +kernel

theorem prime_467 : Nat.Prime 467 := by
  decide +kernel

theorem prime_647263 : Nat.Prime 647263 := by
  apply prime_of_checked 647263 3 [2,3,3,7,11,467] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 647263)^((647263-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 647263)^((647263-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 647263)^((647263-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 647263)^((647263-1)/11)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h467 : (3 : ZMod 647263)^((647263-1)/467)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_11,h11,prime_467,h467,True.intro⟩

theorem prime_14239787 : Nat.Prime 14239787 := by
  apply prime_of_checked 14239787 2 [2,11,647263] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 14239787)^((14239787-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 14239787)^((14239787-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h647263 : (2 : ZMod 14239787)^((14239787-1)/647263)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_647263,h647263,True.intro⟩

theorem prime_2961420022817 : Nat.Prime 2961420022817 := by
  apply prime_of_checked 2961420022817 3 [2,2,2,2,2,67,97,14239787] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2961420022817)^((2961420022817-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 2961420022817)^((2961420022817-1)/67)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 2961420022817)^((2961420022817-1)/97)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14239787 : (3 : ZMod 2961420022817)^((2961420022817-1)/14239787)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_67,h67,prime_97,h97,prime_14239787,h14239787,True.intro⟩

theorem prime_409 : Nat.Prime 409 := by
  decide +kernel

theorem prime_37 : Nat.Prime 37 := by
  decide +kernel

theorem prime_761 : Nat.Prime 761 := by
  decide +kernel

theorem prime_1576793 : Nat.Prime 1576793 := by
  apply prime_of_checked 1576793 3 [2,2,2,7,37,761] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1576793)^((1576793-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1576793)^((1576793-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 1576793)^((1576793-1)/37)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (3 : ZMod 1576793)^((1576793-1)/761)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_37,h37,prime_761,h761,True.intro⟩

theorem prime_3153587 : Nat.Prime 3153587 := by
  apply prime_of_checked 3153587 2 [2,1576793] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3153587)^((3153587-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1576793 : (2 : ZMod 3153587)^((3153587-1)/1576793)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1576793,h1576793,True.intro⟩

theorem prime_18057439163 : Nat.Prime 18057439163 := by
  apply prime_of_checked 18057439163 2 [2,7,409,3153587] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18057439163)^((18057439163-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 18057439163)^((18057439163-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h409 : (2 : ZMod 18057439163)^((18057439163-1)/409)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3153587 : (2 : ZMod 18057439163)^((18057439163-1)/3153587)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_409,h409,prime_3153587,h3153587,True.intro⟩

theorem prime_2961420022733 : Nat.Prime 2961420022733 := by
  apply prime_of_checked 2961420022733 2 [2,2,41,18057439163] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961420022733)^((2961420022733-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2961420022733)^((2961420022733-1)/41)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18057439163 : (2 : ZMod 2961420022733)^((2961420022733-1)/18057439163)≠1 := power_ne_one [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_41,h41,prime_18057439163,h18057439163,True.intro⟩

theorem prime_211 : Nat.Prime 211 := by
  decide +kernel

theorem prime_1303 : Nat.Prime 1303 := by
  decide +kernel

theorem prime_11484643 : Nat.Prime 11484643 := by
  apply prime_of_checked 11484643 2 [2,3,13,113,1303] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11484643)^((11484643-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11484643)^((11484643-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11484643)^((11484643-1)/13)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 11484643)^((11484643-1)/113)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (2 : ZMod 11484643)^((11484643-1)/1303)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_113,h113,prime_1303,h1303,True.intro⟩

theorem prime_2946683762369 : Nat.Prime 2946683762369 := by
  apply prime_of_checked 2946683762369 3 [2,2,2,2,2,2,19,211,11484643] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683762369)^((2946683762369-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2946683762369)^((2946683762369-1)/19)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (3 : ZMod 2946683762369)^((2946683762369-1)/211)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11484643 : (3 : ZMod 2946683762369)^((2946683762369-1)/11484643)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_211,h211,prime_11484643,h11484643,True.intro⟩

theorem prime_4999 : Nat.Prime 4999 := by
  decide +kernel

theorem prime_89983 : Nat.Prime 89983 := by
  apply prime_of_checked 89983 3 [2,3,3,4999] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 89983)^((89983-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 89983)^((89983-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4999 : (3 : ZMod 89983)^((89983-1)/4999)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_4999,h4999,True.intro⟩

theorem prime_1079797 : Nat.Prime 1079797 := by
  apply prime_of_checked 1079797 5 [2,2,3,89983] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1079797)^((1079797-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1079797)^((1079797-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89983 : (5 : ZMod 1079797)^((1079797-1)/89983)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_89983,h89983,True.intro⟩

end A154258.FourthWindowPrimes
