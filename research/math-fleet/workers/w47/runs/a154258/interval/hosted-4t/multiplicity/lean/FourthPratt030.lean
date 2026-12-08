import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt029
import FourthPratt002
import FourthPratt004
import FourthPratt021
import FourthPratt017
import FourthPratt008
import FourthPratt007

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_1158302179 : Nat.Prime 1158302179 := by
  apply prime_of_checked 1158302179 2 [2,3,3,11,107,54673] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1158302179)^((1158302179-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1158302179)^((1158302179-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1158302179)^((1158302179-1)/11)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 1158302179)^((1158302179-1)/107)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h54673 : (2 : ZMod 1158302179)^((1158302179-1)/54673)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_107,h107,prime_54673,h54673,True.intro⟩

theorem prime_3000002643611 : Nat.Prime 3000002643611 := by
  apply prime_of_checked 3000002643611 6 [2,5,7,37,1158302179] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000002643611)^((3000002643611-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3000002643611)^((3000002643611-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 3000002643611)^((3000002643611-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 3000002643611)^((3000002643611-1)/37)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1158302179 : (6 : ZMod 3000002643611)^((3000002643611-1)/1158302179)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_37,h37,prime_1158302179,h1158302179,True.intro⟩

theorem prime_115384717061 : Nat.Prime 115384717061 := by
  apply prime_of_checked 115384717061 2 [2,2,5,47,71,929,1861] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 115384717061)^((115384717061-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 115384717061)^((115384717061-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 115384717061)^((115384717061-1)/47)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 115384717061)^((115384717061-1)/71)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h929 : (2 : ZMod 115384717061)^((115384717061-1)/929)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1861 : (2 : ZMod 115384717061)^((115384717061-1)/1861)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_47,h47,prime_71,h71,prime_929,h929,prime_1861,h1861,True.intro⟩

theorem prime_3000002643587 : Nat.Prime 3000002643587 := by
  apply prime_of_checked 3000002643587 2 [2,13,115384717061] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002643587)^((3000002643587-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 3000002643587)^((3000002643587-1)/13)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h115384717061 : (2 : ZMod 3000002643587)^((3000002643587-1)/115384717061)≠1 := power_ne_one [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_115384717061,h115384717061,True.intro⟩

theorem prime_5683 : Nat.Prime 5683 := by
  decide +kernel

theorem prime_24109 : Nat.Prime 24109 := by
  apply prime_of_checked 24109 2 [2,2,3,7,7,41] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 24109)^((24109-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 24109)^((24109-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 24109)^((24109-1)/7)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 24109)^((24109-1)/41)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_41,h41,True.intro⟩

theorem prime_214285903109 : Nat.Prime 214285903109 := by
  apply prime_of_checked 214285903109 2 [2,2,17,23,5683,24109] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 214285903109)^((214285903109-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 214285903109)^((214285903109-1)/17)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 214285903109)^((214285903109-1)/23)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5683 : (2 : ZMod 214285903109)^((214285903109-1)/5683)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h24109 : (2 : ZMod 214285903109)^((214285903109-1)/24109)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_17,h17,prime_23,h23,prime_5683,h5683,prime_24109,h24109,True.intro⟩

theorem prime_3000002643527 : Nat.Prime 3000002643527 := by
  apply prime_of_checked 3000002643527 5 [2,7,214285903109] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002643527)^((3000002643527-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3000002643527)^((3000002643527-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h214285903109 : (5 : ZMod 3000002643527)^((3000002643527-1)/214285903109)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_214285903109,h214285903109,True.intro⟩

theorem prime_4969 : Nat.Prime 4969 := by
  decide +kernel

theorem prime_21754283 : Nat.Prime 21754283 := by
  apply prime_of_checked 21754283 2 [2,11,199,4969] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 21754283)^((21754283-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 21754283)^((21754283-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 21754283)^((21754283-1)/199)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4969 : (2 : ZMod 21754283)^((21754283-1)/4969)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_199,h199,prime_4969,h4969,True.intro⟩

theorem prime_88235371849 : Nat.Prime 88235371849 := by
  apply prime_of_checked 88235371849 38 [2,2,2,3,13,13,21754283] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (38 : ZMod 88235371849)^((88235371849-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (38 : ZMod 88235371849)^((88235371849-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (38 : ZMod 88235371849)^((88235371849-1)/13)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21754283 : (38 : ZMod 88235371849)^((88235371849-1)/21754283)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_13,h13,prime_21754283,h21754283,True.intro⟩

theorem prime_3000002642867 : Nat.Prime 3000002642867 := by
  apply prime_of_checked 3000002642867 2 [2,17,88235371849] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002642867)^((3000002642867-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3000002642867)^((3000002642867-1)/17)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h88235371849 : (2 : ZMod 3000002642867)^((3000002642867-1)/88235371849)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_88235371849,h88235371849,True.intro⟩

theorem prime_587 : Nat.Prime 587 := by
  decide +kernel

theorem prime_152833 : Nat.Prime 152833 := by
  apply prime_of_checked 152833 5 [2,2,2,2,2,2,2,2,3,199] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 152833)^((152833-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 152833)^((152833-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (5 : ZMod 152833)^((152833-1)/199)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_199,h199,True.intro⟩

theorem prime_3362327 : Nat.Prime 3362327 := by
  apply prime_of_checked 3362327 5 [2,11,152833] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3362327)^((3362327-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 3362327)^((3362327-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h152833 : (5 : ZMod 3362327)^((3362327-1)/152833)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_152833,h152833,True.intro⟩

theorem prime_375000330311 : Nat.Prime 375000330311 := by
  apply prime_of_checked 375000330311 38 [2,5,19,587,3362327] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (38 : ZMod 375000330311)^((375000330311-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (38 : ZMod 375000330311)^((375000330311-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (38 : ZMod 375000330311)^((375000330311-1)/19)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (38 : ZMod 375000330311)^((375000330311-1)/587)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3362327 : (38 : ZMod 375000330311)^((375000330311-1)/3362327)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_19,h19,prime_587,h587,prime_3362327,h3362327,True.intro⟩

theorem prime_3000002642489 : Nat.Prime 3000002642489 := by
  apply prime_of_checked 3000002642489 3 [2,2,2,375000330311] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002642489)^((3000002642489-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h375000330311 : (3 : ZMod 3000002642489)^((3000002642489-1)/375000330311)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_375000330311,h375000330311,True.intro⟩

theorem prime_4219 : Nat.Prime 4219 := by
  decide +kernel

theorem prime_4357 : Nat.Prime 4357 := by
  decide +kernel

theorem prime_148139 : Nat.Prime 148139 := by
  apply prime_of_checked 148139 2 [2,17,4357] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 148139)^((148139-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 148139)^((148139-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4357 : (2 : ZMod 148139)^((148139-1)/4357)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_4357,h4357,True.intro⟩

theorem prime_296279 : Nat.Prime 296279 := by
  apply prime_of_checked 296279 7 [2,148139] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 296279)^((296279-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h148139 : (7 : ZMod 296279)^((296279-1)/148139)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_148139,h148139,True.intro⟩

theorem prime_3000002642401 : Nat.Prime 3000002642401 := by
  apply prime_of_checked 3000002642401 13 [2,2,2,2,2,3,5,5,4219,296279] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3000002642401)^((3000002642401-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3000002642401)^((3000002642401-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 3000002642401)^((3000002642401-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4219 : (13 : ZMod 3000002642401)^((3000002642401-1)/4219)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h296279 : (13 : ZMod 3000002642401)^((3000002642401-1)/296279)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_4219,h4219,prime_296279,h296279,True.intro⟩

theorem prime_137177 : Nat.Prime 137177 := by
  apply prime_of_checked 137177 3 [2,2,2,13,1319] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 137177)^((137177-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 137177)^((137177-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1319 : (3 : ZMod 137177)^((137177-1)/1319)≠1 := power_ne_one [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_1319,h1319,True.intro⟩

theorem prime_3292249 : Nat.Prime 3292249 := by
  apply prime_of_checked 3292249 34 [2,2,2,3,137177] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (34 : ZMod 3292249)^((3292249-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (34 : ZMod 3292249)^((3292249-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137177 : (34 : ZMod 3292249)^((3292249-1)/137177)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_137177,h137177,True.intro⟩

theorem prime_2232144823 : Nat.Prime 2232144823 := by
  apply prime_of_checked 2232144823 6 [2,3,113,3292249] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2232144823)^((2232144823-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2232144823)^((2232144823-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (6 : ZMod 2232144823)^((2232144823-1)/113)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3292249 : (6 : ZMod 2232144823)^((2232144823-1)/3292249)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_113,h113,prime_3292249,h3292249,True.intro⟩

theorem prime_3000002642113 : Nat.Prime 3000002642113 := by
  apply prime_of_checked 3000002642113 15 [2,2,2,2,2,2,3,7,2232144823] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 3000002642113)^((3000002642113-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 3000002642113)^((3000002642113-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 3000002642113)^((3000002642113-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2232144823 : (15 : ZMod 3000002642113)^((3000002642113-1)/2232144823)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_2232144823,h2232144823,True.intro⟩

theorem prime_7481 : Nat.Prime 7481 := by
  decide +kernel

theorem prime_14657 : Nat.Prime 14657 := by
  apply prime_of_checked 14657 3 [2,2,2,2,2,2,229] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 14657)^((14657-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (3 : ZMod 14657)^((14657-1)/229)≠1 := power_ne_one [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_229,h229,True.intro⟩

theorem prime_556967 : Nat.Prime 556967 := by
  apply prime_of_checked 556967 5 [2,19,14657] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 556967)^((556967-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 556967)^((556967-1)/19)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14657 : (5 : ZMod 556967)^((556967-1)/14657)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_14657,h14657,True.intro⟩

theorem prime_20050813 : Nat.Prime 20050813 := by
  apply prime_of_checked 20050813 2 [2,2,3,3,556967] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20050813)^((20050813-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 20050813)^((20050813-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h556967 : (2 : ZMod 20050813)^((20050813-1)/556967)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_556967,h556967,True.intro⟩

theorem prime_3000002641061 : Nat.Prime 3000002641061 := by
  apply prime_of_checked 3000002641061 3 [2,2,5,7481,20050813] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002641061)^((3000002641061-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000002641061)^((3000002641061-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7481 : (3 : ZMod 3000002641061)^((3000002641061-1)/7481)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h20050813 : (3 : ZMod 3000002641061)^((3000002641061-1)/20050813)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7481,h7481,prime_20050813,h20050813,True.intro⟩

theorem prime_2161 : Nat.Prime 2161 := by
  decide +kernel

theorem prime_5669 : Nat.Prime 5669 := by
  decide +kernel

theorem prime_20407 : Nat.Prime 20407 := by
  apply prime_of_checked 20407 5 [2,3,19,179] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 20407)^((20407-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 20407)^((20407-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 20407)^((20407-1)/19)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (5 : ZMod 20407)^((20407-1)/179)≠1 := power_ne_one [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_179,h179,True.intro⟩

theorem prime_231374567 : Nat.Prime 231374567 := by
  apply prime_of_checked 231374567 5 [2,5669,20407] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 231374567)^((231374567-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5669 : (5 : ZMod 231374567)^((231374567-1)/5669)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20407 : (5 : ZMod 231374567)^((231374567-1)/20407)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5669,h5669,prime_20407,h20407,True.intro⟩

theorem prime_3000002635723 : Nat.Prime 3000002635723 := by
  apply prime_of_checked 3000002635723 2 [2,3,2161,231374567] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002635723)^((3000002635723-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002635723)^((3000002635723-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2161 : (2 : ZMod 3000002635723)^((3000002635723-1)/2161)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h231374567 : (2 : ZMod 3000002635723)^((3000002635723-1)/231374567)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2161,h2161,prime_231374567,h231374567,True.intro⟩

theorem prime_1571 : Nat.Prime 1571 := by
  decide +kernel

theorem prime_6449 : Nat.Prime 6449 := by
  decide +kernel

end A154258.FourthWindowPrimes
