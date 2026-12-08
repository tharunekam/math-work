import KernelPratt
import FourthPratt001
import FourthPratt026
import FourthPratt002
import FourthPratt005
import FourthPratt024
import FourthPratt006
import FourthPratt003
import FourthPratt009
import FourthPratt008
import FourthPratt015
import FourthPratt013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2946683840011 : Nat.Prime 2946683840011 := by
  apply prime_of_checked 2946683840011 3 [2,3,5,17,3319,1740829] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683840011)^((2946683840011-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2946683840011)^((2946683840011-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2946683840011)^((2946683840011-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2946683840011)^((2946683840011-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3319 : (3 : ZMod 2946683840011)^((2946683840011-1)/3319)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1740829 : (3 : ZMod 2946683840011)^((2946683840011-1)/1740829)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_3319,h3319,prime_1740829,h1740829,True.intro⟩

theorem prime_3823 : Nat.Prime 3823 := by
  decide +kernel

theorem prime_38231 : Nat.Prime 38231 := by
  apply prime_of_checked 38231 13 [2,5,3823] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 38231)^((38231-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 38231)^((38231-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3823 : (13 : ZMod 38231)^((38231-1)/3823)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_3823,h3823,True.intro⟩

theorem prime_76463 : Nat.Prime 76463 := by
  apply prime_of_checked 76463 5 [2,38231] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 76463)^((76463-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38231 : (5 : ZMod 76463)^((76463-1)/38231)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_38231,h38231,True.intro⟩

theorem prime_123517 : Nat.Prime 123517 := by
  apply prime_of_checked 123517 2 [2,2,3,3,47,73] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 123517)^((123517-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 123517)^((123517-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 123517)^((123517-1)/47)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 123517)^((123517-1)/73)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_47,h47,prime_73,h73,True.intro⟩

theorem prime_494069 : Nat.Prime 494069 := by
  apply prime_of_checked 494069 2 [2,2,123517] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 494069)^((494069-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h123517 : (2 : ZMod 494069)^((494069-1)/123517)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_123517,h123517,True.intro⟩

theorem prime_2946683839867 : Nat.Prime 2946683839867 := by
  apply prime_of_checked 2946683839867 5 [2,3,13,76463,494069] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2946683839867)^((2946683839867-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2946683839867)^((2946683839867-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2946683839867)^((2946683839867-1)/13)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h76463 : (5 : ZMod 2946683839867)^((2946683839867-1)/76463)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h494069 : (5 : ZMod 2946683839867)^((2946683839867-1)/494069)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_76463,h76463,prime_494069,h494069,True.intro⟩

theorem prime_104959 : Nat.Prime 104959 := by
  apply prime_of_checked 104959 3 [2,3,3,7,7,7,17] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 104959)^((104959-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 104959)^((104959-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 104959)^((104959-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 104959)^((104959-1)/17)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_7,h7,prime_7,h7,prime_17,h17,True.intro⟩

theorem prime_934033 : Nat.Prime 934033 := by
  apply prime_of_checked 934033 5 [2,2,2,2,3,11,29,61] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 934033)^((934033-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 934033)^((934033-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 934033)^((934033-1)/11)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 934033)^((934033-1)/29)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 934033)^((934033-1)/61)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_29,h29,prime_61,h61,True.intro⟩

theorem prime_2941055089411 : Nat.Prime 2941055089411 := by
  apply prime_of_checked 2941055089411 2 [2,3,5,104959,934033] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2941055089411)^((2941055089411-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2941055089411)^((2941055089411-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2941055089411)^((2941055089411-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h104959 : (2 : ZMod 2941055089411)^((2941055089411-1)/104959)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h934033 : (2 : ZMod 2941055089411)^((2941055089411-1)/934033)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_104959,h104959,prime_934033,h934033,True.intro⟩

theorem prime_184967 : Nat.Prime 184967 := by
  apply prime_of_checked 184967 5 [2,23,4021] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 184967)^((184967-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 184967)^((184967-1)/23)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4021 : (5 : ZMod 184967)^((184967-1)/4021)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_4021,h4021,True.intro⟩

theorem prime_217681 : Nat.Prime 217681 := by
  apply prime_of_checked 217681 22 [2,2,2,2,3,5,907] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (22 : ZMod 217681)^((217681-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 217681)^((217681-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 217681)^((217681-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h907 : (22 : ZMod 217681)^((217681-1)/907)≠1 := power_ne_one [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_907,h907,True.intro⟩

theorem prime_1306087 : Nat.Prime 1306087 := by
  apply prime_of_checked 1306087 3 [2,3,217681] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1306087)^((1306087-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1306087)^((1306087-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h217681 : (3 : ZMod 1306087)^((1306087-1)/217681)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_217681,h217681,True.intro⟩

theorem prime_7836523 : Nat.Prime 7836523 := by
  apply prime_of_checked 7836523 2 [2,3,1306087] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7836523)^((7836523-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7836523)^((7836523-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1306087 : (2 : ZMod 7836523)^((7836523-1)/1306087)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1306087,h1306087,True.intro⟩

theorem prime_2898996299483 : Nat.Prime 2898996299483 := by
  apply prime_of_checked 2898996299483 2 [2,184967,7836523] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898996299483)^((2898996299483-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h184967 : (2 : ZMod 2898996299483)^((2898996299483-1)/184967)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7836523 : (2 : ZMod 2898996299483)^((2898996299483-1)/7836523)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_184967,h184967,prime_7836523,h7836523,True.intro⟩

theorem prime_2917 : Nat.Prime 2917 := by
  decide +kernel

theorem prime_20981 : Nat.Prime 20981 := by
  apply prime_of_checked 20981 2 [2,2,5,1049] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20981)^((20981-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 20981)^((20981-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (2 : ZMod 20981)^((20981-1)/1049)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_1049,h1049,True.intro⟩

theorem prime_46758004829 : Nat.Prime 46758004829 := by
  apply prime_of_checked 46758004829 2 [2,2,191,2917,20981] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 46758004829)^((46758004829-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 46758004829)^((46758004829-1)/191)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2917 : (2 : ZMod 46758004829)^((46758004829-1)/2917)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h20981 : (2 : ZMod 46758004829)^((46758004829-1)/20981)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_191,h191,prime_2917,h2917,prime_20981,h20981,True.intro⟩

theorem prime_2898996299399 : Nat.Prime 2898996299399 := by
  apply prime_of_checked 2898996299399 7 [2,31,46758004829] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2898996299399)^((2898996299399-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 2898996299399)^((2898996299399-1)/31)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h46758004829 : (7 : ZMod 2898996299399)^((2898996299399-1)/46758004829)≠1 := power_ne_one [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_46758004829,h46758004829,True.intro⟩

theorem prime_641 : Nat.Prime 641 := by
  decide +kernel

theorem prime_991 : Nat.Prime 991 := by
  decide +kernel

theorem prime_17839 : Nat.Prime 17839 := by
  apply prime_of_checked 17839 6 [2,3,3,991] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 17839)^((17839-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 17839)^((17839-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h991 : (6 : ZMod 17839)^((17839-1)/991)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_991,h991,True.intro⟩

theorem prime_2898995981677 : Nat.Prime 2898995981677 := by
  apply prime_of_checked 2898995981677 2 [2,2,3,37,571,641,17839] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898995981677)^((2898995981677-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2898995981677)^((2898995981677-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2898995981677)^((2898995981677-1)/37)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (2 : ZMod 2898995981677)^((2898995981677-1)/571)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h641 : (2 : ZMod 2898995981677)^((2898995981677-1)/641)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17839 : (2 : ZMod 2898995981677)^((2898995981677-1)/17839)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_37,h37,prime_571,h571,prime_641,h641,prime_17839,h17839,True.intro⟩

theorem prime_432037577 : Nat.Prime 432037577 := by
  apply prime_of_checked 432037577 3 [2,2,2,31,83,139,151] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 432037577)^((432037577-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 432037577)^((432037577-1)/31)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 432037577)^((432037577-1)/83)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 432037577)^((432037577-1)/139)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 432037577)^((432037577-1)/151)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_31,h31,prime_83,h83,prime_139,h139,prime_151,h151,True.intro⟩

theorem prime_2898972141671 : Nat.Prime 2898972141671 := by
  apply prime_of_checked 2898972141671 7 [2,5,11,61,432037577] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2898972141671)^((2898972141671-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2898972141671)^((2898972141671-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 2898972141671)^((2898972141671-1)/11)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (7 : ZMod 2898972141671)^((2898972141671-1)/61)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h432037577 : (7 : ZMod 2898972141671)^((2898972141671-1)/432037577)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_61,h61,prime_432037577,h432037577,True.intro⟩

theorem prime_3617 : Nat.Prime 3617 := by
  decide +kernel

theorem prime_72341 : Nat.Prime 72341 := by
  apply prime_of_checked 72341 2 [2,2,5,3617] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 72341)^((72341-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 72341)^((72341-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3617 : (2 : ZMod 72341)^((72341-1)/3617)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_3617,h3617,True.intro⟩

theorem prime_2898562805051 : Nat.Prime 2898562805051 := by
  apply prime_of_checked 2898562805051 6 [2,5,5,11,263,277,72341] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2898562805051)^((2898562805051-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2898562805051)^((2898562805051-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 2898562805051)^((2898562805051-1)/11)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (6 : ZMod 2898562805051)^((2898562805051-1)/263)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (6 : ZMod 2898562805051)^((2898562805051-1)/277)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h72341 : (6 : ZMod 2898562805051)^((2898562805051-1)/72341)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_11,h11,prime_263,h263,prime_277,h277,prime_72341,h72341,True.intro⟩

theorem prime_4423 : Nat.Prime 4423 := by
  decide +kernel

theorem prime_2309 : Nat.Prime 2309 := by
  decide +kernel

theorem prime_6599123 : Nat.Prime 6599123 := by
  apply prime_of_checked 6599123 2 [2,1429,2309] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6599123)^((6599123-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (2 : ZMod 6599123)^((6599123-1)/1429)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2309 : (2 : ZMod 6599123)^((6599123-1)/2309)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1429,h1429,prime_2309,h2309,True.intro⟩

theorem prime_2860416260843 : Nat.Prime 2860416260843 := by
  apply prime_of_checked 2860416260843 2 [2,7,7,4423,6599123] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2860416260843)^((2860416260843-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2860416260843)^((2860416260843-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4423 : (2 : ZMod 2860416260843)^((2860416260843-1)/4423)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6599123 : (2 : ZMod 2860416260843)^((2860416260843-1)/6599123)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_4423,h4423,prime_6599123,h6599123,True.intro⟩

theorem prime_1723 : Nat.Prime 1723 := by
  decide +kernel

theorem prime_49993 : Nat.Prime 49993 := by
  apply prime_of_checked 49993 5 [2,2,2,3,2083] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 49993)^((49993-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 49993)^((49993-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2083 : (5 : ZMod 49993)^((49993-1)/2083)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_2083,h2083,True.intro⟩

theorem prime_2735568666763 : Nat.Prime 2735568666763 := by
  apply prime_of_checked 2735568666763 2 [2,3,67,79,1723,49993] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735568666763)^((2735568666763-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2735568666763)^((2735568666763-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 2735568666763)^((2735568666763-1)/67)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 2735568666763)^((2735568666763-1)/79)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1723 : (2 : ZMod 2735568666763)^((2735568666763-1)/1723)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49993 : (2 : ZMod 2735568666763)^((2735568666763-1)/49993)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_67,h67,prime_79,h79,prime_1723,h1723,prime_49993,h49993,True.intro⟩

theorem prime_6089 : Nat.Prime 6089 := by
  decide +kernel

theorem prime_1207699 : Nat.Prime 1207699 := by
  apply prime_of_checked 1207699 3 [2,3,31,43,151] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1207699)^((1207699-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1207699)^((1207699-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1207699)^((1207699-1)/31)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 1207699)^((1207699-1)/43)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 1207699)^((1207699-1)/151)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_43,h43,prime_151,h151,True.intro⟩

end A154258.FourthWindowPrimes
