import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt039
import FourthPratt036
import FourthPratt016
import FourthPratt017
import FourthPratt025
import FourthPratt007
import FourthPratt024
import FourthPratt002
import FourthPratt005
import FourthPratt008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2878633800851 : Nat.Prime 2878633800851 := by
  apply prime_of_checked 2878633800851 10 [2,5,5,17,19,19,83,113027] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2878633800851)^((2878633800851-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 2878633800851)^((2878633800851-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 2878633800851)^((2878633800851-1)/17)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 2878633800851)^((2878633800851-1)/19)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (10 : ZMod 2878633800851)^((2878633800851-1)/83)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113027 : (10 : ZMod 2878633800851)^((2878633800851-1)/113027)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_17,h17,prime_19,h19,prime_19,h19,prime_83,h83,prime_113027,h113027,True.intro⟩

theorem prime_20747 : Nat.Prime 20747 := by
  apply prime_of_checked 20747 5 [2,11,23,41] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 20747)^((20747-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 20747)^((20747-1)/11)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 20747)^((20747-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 20747)^((20747-1)/41)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_23,h23,prime_41,h41,True.intro⟩

theorem prime_7012487 : Nat.Prime 7012487 := by
  apply prime_of_checked 7012487 5 [2,13,13,20747] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 7012487)^((7012487-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 7012487)^((7012487-1)/13)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20747 : (5 : ZMod 7012487)^((7012487-1)/20747)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_13,h13,prime_20747,h20747,True.intro⟩

theorem prime_5820364211 : Nat.Prime 5820364211 := by
  apply prime_of_checked 5820364211 2 [2,5,83,7012487] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 5820364211)^((5820364211-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5820364211)^((5820364211-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 5820364211)^((5820364211-1)/83)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7012487 : (2 : ZMod 5820364211)^((5820364211-1)/7012487)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_83,h83,prime_7012487,h7012487,True.intro⟩

theorem prime_2735571179171 : Nat.Prime 2735571179171 := by
  apply prime_of_checked 2735571179171 2 [2,5,47,5820364211] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735571179171)^((2735571179171-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2735571179171)^((2735571179171-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2735571179171)^((2735571179171-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5820364211 : (2 : ZMod 2735571179171)^((2735571179171-1)/5820364211)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_47,h47,prime_5820364211,h5820364211,True.intro⟩

theorem prime_77377 : Nat.Prime 77377 := by
  apply prime_of_checked 77377 5 [2,2,2,2,2,2,3,13,31] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 77377)^((77377-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 77377)^((77377-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 77377)^((77377-1)/13)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 77377)^((77377-1)/31)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_31,h31,True.intro⟩

theorem prime_15197616571 : Nat.Prime 15197616571 := by
  apply prime_of_checked 15197616571 2 [2,3,5,6547,77377] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 15197616571)^((15197616571-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15197616571)^((15197616571-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 15197616571)^((15197616571-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6547 : (2 : ZMod 15197616571)^((15197616571-1)/6547)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h77377 : (2 : ZMod 15197616571)^((15197616571-1)/77377)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_6547,h6547,prime_77377,h77377,True.intro⟩

theorem prime_455928497131 : Nat.Prime 455928497131 := by
  apply prime_of_checked 455928497131 2 [2,3,5,15197616571] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 455928497131)^((455928497131-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 455928497131)^((455928497131-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 455928497131)^((455928497131-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15197616571 : (2 : ZMod 455928497131)^((455928497131-1)/15197616571)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_15197616571,h15197616571,True.intro⟩

theorem prime_2735570982787 : Nat.Prime 2735570982787 := by
  apply prime_of_checked 2735570982787 3 [2,3,455928497131] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2735570982787)^((2735570982787-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2735570982787)^((2735570982787-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h455928497131 : (3 : ZMod 2735570982787)^((2735570982787-1)/455928497131)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_455928497131,h455928497131,True.intro⟩

theorem prime_3803 : Nat.Prime 3803 := by
  decide +kernel

theorem prime_125711 : Nat.Prime 125711 := by
  apply prime_of_checked 125711 11 [2,5,13,967] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 125711)^((125711-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 125711)^((125711-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 125711)^((125711-1)/13)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h967 : (11 : ZMod 125711)^((125711-1)/967)≠1 := power_ne_one [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_13,h13,prime_967,h967,True.intro⟩

theorem prime_2735567654627 : Nat.Prime 2735567654627 := by
  apply prime_of_checked 2735567654627 2 [2,2861,3803,125711] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735567654627)^((2735567654627-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2861 : (2 : ZMod 2735567654627)^((2735567654627-1)/2861)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3803 : (2 : ZMod 2735567654627)^((2735567654627-1)/3803)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h125711 : (2 : ZMod 2735567654627)^((2735567654627-1)/125711)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2861,h2861,prime_3803,h3803,prime_125711,h125711,True.intro⟩

theorem prime_19309 : Nat.Prime 19309 := by
  apply prime_of_checked 19309 6 [2,2,3,1609] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 19309)^((19309-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 19309)^((19309-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1609 : (6 : ZMod 19309)^((19309-1)/1609)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1609,h1609,True.intro⟩

theorem prime_231709 : Nat.Prime 231709 := by
  apply prime_of_checked 231709 6 [2,2,3,19309] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 231709)^((231709-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 231709)^((231709-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19309 : (6 : ZMod 231709)^((231709-1)/19309)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_19309,h19309,True.intro⟩

theorem prime_1317274933361 : Nat.Prime 1317274933361 := by
  apply prime_of_checked 1317274933361 3 [2,2,2,2,5,179,397,231709] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1317274933361)^((1317274933361-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1317274933361)^((1317274933361-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 1317274933361)^((1317274933361-1)/179)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (3 : ZMod 1317274933361)^((1317274933361-1)/397)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h231709 : (3 : ZMod 1317274933361)^((1317274933361-1)/231709)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_179,h179,prime_397,h397,prime_231709,h231709,True.intro⟩

theorem prime_2634549866723 : Nat.Prime 2634549866723 := by
  apply prime_of_checked 2634549866723 2 [2,1317274933361] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2634549866723)^((2634549866723-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1317274933361 : (2 : ZMod 2634549866723)^((2634549866723-1)/1317274933361)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1317274933361,h1317274933361,True.intro⟩

theorem prime_67453 : Nat.Prime 67453 := by
  apply prime_of_checked 67453 2 [2,2,3,7,11,73] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 67453)^((67453-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 67453)^((67453-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 67453)^((67453-1)/7)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 67453)^((67453-1)/11)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 67453)^((67453-1)/73)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_11,h11,prime_73,h73,True.intro⟩

theorem prime_1483967 : Nat.Prime 1483967 := by
  apply prime_of_checked 1483967 5 [2,11,67453] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1483967)^((1483967-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 1483967)^((1483967-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67453 : (5 : ZMod 1483967)^((1483967-1)/67453)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_67453,h67453,True.intro⟩

theorem prime_65294549 : Nat.Prime 65294549 := by
  apply prime_of_checked 65294549 2 [2,2,11,1483967] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 65294549)^((65294549-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 65294549)^((65294549-1)/11)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1483967 : (2 : ZMod 65294549)^((65294549-1)/1483967)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_1483967,h1483967,True.intro⟩

theorem prime_2408715912611 : Nat.Prime 2408715912611 := by
  apply prime_of_checked 2408715912611 2 [2,5,7,17,31,65294549] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2408715912611)^((2408715912611-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2408715912611)^((2408715912611-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2408715912611)^((2408715912611-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2408715912611)^((2408715912611-1)/17)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2408715912611)^((2408715912611-1)/31)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h65294549 : (2 : ZMod 2408715912611)^((2408715912611-1)/65294549)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_17,h17,prime_31,h31,prime_65294549,h65294549,True.intro⟩

theorem prime_2417 : Nat.Prime 2417 := by
  decide +kernel

theorem prime_2311 : Nat.Prime 2311 := by
  decide +kernel

theorem prime_138661 : Nat.Prime 138661 := by
  apply prime_of_checked 138661 6 [2,2,3,5,2311] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 138661)^((138661-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 138661)^((138661-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 138661)^((138661-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2311 : (6 : ZMod 138661)^((138661-1)/2311)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_2311,h2311,True.intro⟩

theorem prime_28841489 : Nat.Prime 28841489 := by
  apply prime_of_checked 28841489 3 [2,2,2,2,13,138661] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 28841489)^((28841489-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 28841489)^((28841489-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h138661 : (3 : ZMod 28841489)^((28841489-1)/138661)≠1 := power_ne_one [false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_138661,h138661,True.intro⟩

theorem prime_2370135883043 : Nat.Prime 2370135883043 := by
  apply prime_of_checked 2370135883043 2 [2,17,2417,28841489] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2370135883043)^((2370135883043-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2370135883043)^((2370135883043-1)/17)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2417 : (2 : ZMod 2370135883043)^((2370135883043-1)/2417)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h28841489 : (2 : ZMod 2370135883043)^((2370135883043-1)/28841489)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_2417,h2417,prime_28841489,h28841489,True.intro⟩

theorem prime_99551 : Nat.Prime 99551 := by
  apply prime_of_checked 99551 7 [2,5,5,11,181] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 99551)^((99551-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 99551)^((99551-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 99551)^((99551-1)/11)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (7 : ZMod 99551)^((99551-1)/181)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_11,h11,prime_181,h181,True.intro⟩

theorem prime_199103 : Nat.Prime 199103 := by
  apply prime_of_checked 199103 5 [2,99551] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 199103)^((199103-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h99551 : (5 : ZMod 199103)^((199103-1)/99551)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_99551,h99551,True.intro⟩

theorem prime_2307712082033 : Nat.Prime 2307712082033 := by
  apply prime_of_checked 2307712082033 3 [2,2,2,2,7,239,433,199103] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2307712082033)^((2307712082033-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2307712082033)^((2307712082033-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (3 : ZMod 2307712082033)^((2307712082033-1)/239)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h433 : (3 : ZMod 2307712082033)^((2307712082033-1)/433)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199103 : (3 : ZMod 2307712082033)^((2307712082033-1)/199103)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_239,h239,prime_433,h433,prime_199103,h199103,True.intro⟩

theorem prime_541 : Nat.Prime 541 := by
  decide +kernel

theorem prime_587527 : Nat.Prime 587527 := by
  apply prime_of_checked 587527 3 [2,3,181,541] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 587527)^((587527-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 587527)^((587527-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 587527)^((587527-1)/181)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h541 : (3 : ZMod 587527)^((587527-1)/541)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_181,h181,prime_541,h541,True.intro⟩

theorem prime_1373638127 : Nat.Prime 1373638127 := by
  apply prime_of_checked 1373638127 5 [2,7,167,587527] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1373638127)^((1373638127-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 1373638127)^((1373638127-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (5 : ZMod 1373638127)^((1373638127-1)/167)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h587527 : (5 : ZMod 1373638127)^((1373638127-1)/587527)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_167,h167,prime_587527,h587527,True.intro⟩

theorem prime_82418287621 : Nat.Prime 82418287621 := by
  apply prime_of_checked 82418287621 11 [2,2,3,5,1373638127] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 82418287621)^((82418287621-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 82418287621)^((82418287621-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 82418287621)^((82418287621-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1373638127 : (11 : ZMod 82418287621)^((82418287621-1)/1373638127)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_1373638127,h1373638127,True.intro⟩

end A154258.FourthWindowPrimes
