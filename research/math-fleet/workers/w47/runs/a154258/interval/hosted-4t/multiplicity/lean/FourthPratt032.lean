import KernelPratt
import FourthPratt001
import FourthPratt007
import FourthPratt031
import FourthPratt025
import FourthPratt003
import FourthPratt015
import FourthPratt023
import FourthPratt002
import FourthPratt009
import FourthPratt006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_604595413 : Nat.Prime 604595413 := by
  apply prime_of_checked 604595413 2 [2,2,3,3,17,179,5519] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 604595413)^((604595413-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 604595413)^((604595413-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 604595413)^((604595413-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (2 : ZMod 604595413)^((604595413-1)/179)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5519 : (2 : ZMod 604595413)^((604595413-1)/5519)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_179,h179,prime_5519,h5519,True.intro⟩

theorem prime_3000002439307 : Nat.Prime 3000002439307 := by
  apply prime_of_checked 3000002439307 2 [2,3,827,604595413] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002439307)^((3000002439307-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002439307)^((3000002439307-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (2 : ZMod 3000002439307)^((3000002439307-1)/827)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h604595413 : (2 : ZMod 3000002439307)^((3000002439307-1)/604595413)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_827,h827,prime_604595413,h604595413,True.intro⟩

theorem prime_6681817 : Nat.Prime 6681817 := by
  apply prime_of_checked 6681817 5 [2,2,2,3,3,17,53,103] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 6681817)^((6681817-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6681817)^((6681817-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 6681817)^((6681817-1)/17)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 6681817)^((6681817-1)/53)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 6681817)^((6681817-1)/103)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_53,h53,prime_103,h103,True.intro⟩

theorem prime_40090903 : Nat.Prime 40090903 := by
  apply prime_of_checked 40090903 3 [2,3,6681817] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 40090903)^((40090903-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 40090903)^((40090903-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6681817 : (3 : ZMod 40090903)^((40090903-1)/6681817)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_6681817,h6681817,True.intro⟩

theorem prime_3000002271491 : Nat.Prime 3000002271491 := by
  apply prime_of_checked 3000002271491 2 [2,5,7,1069,40090903] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002271491)^((3000002271491-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000002271491)^((3000002271491-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000002271491)^((3000002271491-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1069 : (2 : ZMod 3000002271491)^((3000002271491-1)/1069)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h40090903 : (2 : ZMod 3000002271491)^((3000002271491-1)/40090903)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_1069,h1069,prime_40090903,h40090903,True.intro⟩

theorem prime_1483 : Nat.Prime 1483 := by
  decide +kernel

theorem prime_20399 : Nat.Prime 20399 := by
  apply prime_of_checked 20399 7 [2,7,31,47] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 20399)^((20399-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 20399)^((20399-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 20399)^((20399-1)/31)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (7 : ZMod 20399)^((20399-1)/47)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_31,h31,prime_47,h47,True.intro⟩

theorem prime_3000002271457 : Nat.Prime 3000002271457 := by
  apply prime_of_checked 3000002271457 10 [2,2,2,2,2,3,1033,1483,20399] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 3000002271457)^((3000002271457-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 3000002271457)^((3000002271457-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1033 : (10 : ZMod 3000002271457)^((3000002271457-1)/1033)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1483 : (10 : ZMod 3000002271457)^((3000002271457-1)/1483)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h20399 : (10 : ZMod 3000002271457)^((3000002271457-1)/20399)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1033,h1033,prime_1483,h1483,prime_20399,h20399,True.intro⟩

theorem prime_34511 : Nat.Prime 34511 := by
  apply prime_of_checked 34511 7 [2,5,7,17,29] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 34511)^((34511-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 34511)^((34511-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 34511)^((34511-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 34511)^((34511-1)/17)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 34511)^((34511-1)/29)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_17,h17,prime_29,h29,True.intro⟩

theorem prime_1311419 : Nat.Prime 1311419 := by
  apply prime_of_checked 1311419 2 [2,19,34511] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1311419)^((1311419-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1311419)^((1311419-1)/19)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h34511 : (2 : ZMod 1311419)^((1311419-1)/34511)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_34511,h34511,True.intro⟩

theorem prime_65570951 : Nat.Prime 65570951 := by
  apply prime_of_checked 65570951 29 [2,5,5,1311419] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (29 : ZMod 65570951)^((65570951-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (29 : ZMod 65570951)^((65570951-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1311419 : (29 : ZMod 65570951)^((65570951-1)/1311419)≠1 := power_ne_one [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_1311419,h1311419,True.intro⟩

theorem prime_3000002150153 : Nat.Prime 3000002150153 := by
  apply prime_of_checked 3000002150153 3 [2,2,2,7,19,43,65570951] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002150153)^((3000002150153-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3000002150153)^((3000002150153-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 3000002150153)^((3000002150153-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 3000002150153)^((3000002150153-1)/43)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h65570951 : (3 : ZMod 3000002150153)^((3000002150153-1)/65570951)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_19,h19,prime_43,h43,prime_65570951,h65570951,True.intro⟩

theorem prime_586921 : Nat.Prime 586921 := by
  apply prime_of_checked 586921 14 [2,2,2,3,5,67,73] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 586921)^((586921-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 586921)^((586921-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 586921)^((586921-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (14 : ZMod 586921)^((586921-1)/67)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (14 : ZMod 586921)^((586921-1)/73)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_67,h67,prime_73,h73,True.intro⟩

theorem prime_79821257 : Nat.Prime 79821257 := by
  apply prime_of_checked 79821257 3 [2,2,2,17,586921] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 79821257)^((79821257-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 79821257)^((79821257-1)/17)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h586921 : (3 : ZMod 79821257)^((79821257-1)/586921)≠1 := power_ne_one [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_17,h17,prime_586921,h586921,True.intro⟩

theorem prime_478927543 : Nat.Prime 478927543 := by
  apply prime_of_checked 478927543 31 [2,3,79821257] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (31 : ZMod 478927543)^((478927543-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (31 : ZMod 478927543)^((478927543-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79821257 : (31 : ZMod 478927543)^((478927543-1)/79821257)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_79821257,h79821257,True.intro⟩

theorem prime_3000002129353 : Nat.Prime 3000002129353 := by
  apply prime_of_checked 3000002129353 5 [2,2,2,3,3,3,29,478927543] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002129353)^((3000002129353-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000002129353)^((3000002129353-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 3000002129353)^((3000002129353-1)/29)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h478927543 : (5 : ZMod 3000002129353)^((3000002129353-1)/478927543)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_29,h29,prime_478927543,h478927543,True.intro⟩

theorem prime_2551 : Nat.Prime 2551 := by
  decide +kernel

theorem prime_71429 : Nat.Prime 71429 := by
  apply prime_of_checked 71429 2 [2,2,7,2551] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 71429)^((71429-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 71429)^((71429-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2551 : (2 : ZMod 71429)^((71429-1)/2551)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_2551,h2551,True.intro⟩

theorem prime_3142877 : Nat.Prime 3142877 := by
  apply prime_of_checked 3142877 2 [2,2,11,71429] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3142877)^((3142877-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3142877)^((3142877-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71429 : (2 : ZMod 3142877)^((3142877-1)/71429)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_71429,h71429,True.intro⟩

theorem prime_3000001811581 : Nat.Prime 3000001811581 := by
  apply prime_of_checked 3000001811581 2 [2,2,3,3,5,5303,3142877] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000001811581)^((3000001811581-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000001811581)^((3000001811581-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000001811581)^((3000001811581-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5303 : (2 : ZMod 3000001811581)^((3000001811581-1)/5303)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3142877 : (2 : ZMod 3000001811581)^((3000001811581-1)/3142877)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5303,h5303,prime_3142877,h3142877,True.intro⟩

theorem prime_2897 : Nat.Prime 2897 := by
  decide +kernel

theorem prime_659 : Nat.Prime 659 := by
  decide +kernel

theorem prime_21089 : Nat.Prime 21089 := by
  apply prime_of_checked 21089 3 [2,2,2,2,2,659] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 21089)^((21089-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h659 : (3 : ZMod 21089)^((21089-1)/659)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_659,h659,True.intro⟩

theorem prime_2783749 : Nat.Prime 2783749 := by
  apply prime_of_checked 2783749 2 [2,2,3,11,21089] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2783749)^((2783749-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2783749)^((2783749-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2783749)^((2783749-1)/11)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21089 : (2 : ZMod 2783749)^((2783749-1)/21089)≠1 := power_ne_one [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_21089,h21089,True.intro⟩

theorem prime_3000001757317 : Nat.Prime 3000001757317 := by
  apply prime_of_checked 3000001757317 6 [2,2,3,31,2897,2783749] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000001757317)^((3000001757317-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000001757317)^((3000001757317-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (6 : ZMod 3000001757317)^((3000001757317-1)/31)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2897 : (6 : ZMod 3000001757317)^((3000001757317-1)/2897)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2783749 : (6 : ZMod 3000001757317)^((3000001757317-1)/2783749)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_31,h31,prime_2897,h2897,prime_2783749,h2783749,True.intro⟩

theorem prime_2431837 : Nat.Prime 2431837 := by
  apply prime_of_checked 2431837 2 [2,2,3,3,3,11,23,89] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2431837)^((2431837-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2431837)^((2431837-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2431837)^((2431837-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2431837)^((2431837-1)/23)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 2431837)^((2431837-1)/89)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_11,h11,prime_23,h23,prime_89,h89,True.intro⟩

theorem prime_3000001669333 : Nat.Prime 3000001669333 := by
  apply prime_of_checked 3000001669333 2 [2,2,3,223,461,2431837] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000001669333)^((3000001669333-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000001669333)^((3000001669333-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 3000001669333)^((3000001669333-1)/223)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (2 : ZMod 3000001669333)^((3000001669333-1)/461)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2431837 : (2 : ZMod 3000001669333)^((3000001669333-1)/2431837)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_223,h223,prime_461,h461,prime_2431837,h2431837,True.intro⟩

theorem prime_317 : Nat.Prime 317 := by
  decide +kernel

theorem prime_6113 : Nat.Prime 6113 := by
  decide +kernel

theorem prime_12227 : Nat.Prime 12227 := by
  apply prime_of_checked 12227 2 [2,6113] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12227)^((12227-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6113 : (2 : ZMod 12227)^((12227-1)/6113)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6113,h6113,True.intro⟩

theorem prime_366811 : Nat.Prime 366811 := by
  apply prime_of_checked 366811 2 [2,3,5,12227] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 366811)^((366811-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 366811)^((366811-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 366811)^((366811-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12227 : (2 : ZMod 366811)^((366811-1)/12227)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_12227,h12227,True.intro⟩

theorem prime_3000000444601 : Nat.Prime 3000000444601 := by
  apply prime_of_checked 3000000444601 7 [2,2,2,3,5,5,43,317,366811] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000000444601)^((3000000444601-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3000000444601)^((3000000444601-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 3000000444601)^((3000000444601-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 3000000444601)^((3000000444601-1)/43)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (7 : ZMod 3000000444601)^((3000000444601-1)/317)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h366811 : (7 : ZMod 3000000444601)^((3000000444601-1)/366811)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_43,h43,prime_317,h317,prime_366811,h366811,True.intro⟩

theorem prime_1867 : Nat.Prime 1867 := by
  decide +kernel

theorem prime_68881 : Nat.Prime 68881 := by
  apply prime_of_checked 68881 22 [2,2,2,2,3,5,7,41] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (22 : ZMod 68881)^((68881-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 68881)^((68881-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 68881)^((68881-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (22 : ZMod 68881)^((68881-1)/7)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (22 : ZMod 68881)^((68881-1)/41)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_41,h41,True.intro⟩

end A154258.FourthWindowPrimes
