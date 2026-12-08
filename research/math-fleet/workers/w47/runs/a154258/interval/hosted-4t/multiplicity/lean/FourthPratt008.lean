import KernelPratt
import FourthPratt001
import FourthPratt002
import FourthPratt006
import FourthPratt007
import FourthPratt003
import FourthPratt005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999936617259 : Nat.Prime 2999936617259 := by
  apply prime_of_checked 2999936617259 2 [2,7,37,139,41664629] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999936617259)^((2999936617259-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999936617259)^((2999936617259-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2999936617259)^((2999936617259-1)/37)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 2999936617259)^((2999936617259-1)/139)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41664629 : (2 : ZMod 2999936617259)^((2999936617259-1)/41664629)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_37,h37,prime_139,h139,prime_41664629,h41664629,True.intro⟩

theorem prime_232777 : Nat.Prime 232777 := by
  apply prime_of_checked 232777 5 [2,2,2,3,3,53,61] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 232777)^((232777-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 232777)^((232777-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 232777)^((232777-1)/53)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 232777)^((232777-1)/61)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_53,h53,prime_61,h61,True.intro⟩

theorem prime_21881039 : Nat.Prime 21881039 := by
  apply prime_of_checked 21881039 11 [2,47,232777] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 21881039)^((21881039-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (11 : ZMod 21881039)^((21881039-1)/47)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h232777 : (11 : ZMod 21881039)^((21881039-1)/232777)≠1 := power_ne_one [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_232777,h232777,True.intro⟩

theorem prime_2999934208979 : Nat.Prime 2999934208979 := by
  apply prime_of_checked 2999934208979 2 [2,7,7,1399,21881039] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999934208979)^((2999934208979-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999934208979)^((2999934208979-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1399 : (2 : ZMod 2999934208979)^((2999934208979-1)/1399)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21881039 : (2 : ZMod 2999934208979)^((2999934208979-1)/21881039)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_1399,h1399,prime_21881039,h21881039,True.intro⟩

theorem prime_8221 : Nat.Prime 8221 := by
  decide +kernel

theorem prime_8287 : Nat.Prime 8287 := by
  decide +kernel

theorem prime_33149 : Nat.Prime 33149 := by
  apply prime_of_checked 33149 2 [2,2,8287] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 33149)^((33149-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8287 : (2 : ZMod 33149)^((33149-1)/8287)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_8287,h8287,True.intro⟩

theorem prime_1060769 : Nat.Prime 1060769 := by
  apply prime_of_checked 1060769 3 [2,2,2,2,2,33149] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1060769)^((1060769-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h33149 : (3 : ZMod 1060769)^((1060769-1)/33149)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_33149,h33149,True.intro⟩

theorem prime_2999880190457 : Nat.Prime 2999880190457 := by
  apply prime_of_checked 2999880190457 3 [2,2,2,43,8221,1060769] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999880190457)^((2999880190457-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 2999880190457)^((2999880190457-1)/43)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8221 : (3 : ZMod 2999880190457)^((2999880190457-1)/8221)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1060769 : (3 : ZMod 2999880190457)^((2999880190457-1)/1060769)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_43,h43,prime_8221,h8221,prime_1060769,h1060769,True.intro⟩

theorem prime_277 : Nat.Prime 277 := by
  decide +kernel

theorem prime_1979147 : Nat.Prime 1979147 := by
  apply prime_of_checked 1979147 2 [2,13,163,467] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1979147)^((1979147-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1979147)^((1979147-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 1979147)^((1979147-1)/163)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h467 : (2 : ZMod 1979147)^((1979147-1)/467)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_163,h163,prime_467,h467,True.intro⟩

theorem prime_2999880190369 : Nat.Prime 2999880190369 := by
  apply prime_of_checked 2999880190369 11 [2,2,2,2,2,3,3,19,277,1979147] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2999880190369)^((2999880190369-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2999880190369)^((2999880190369-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 2999880190369)^((2999880190369-1)/19)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (11 : ZMod 2999880190369)^((2999880190369-1)/277)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1979147 : (11 : ZMod 2999880190369)^((2999880190369-1)/1979147)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_19,h19,prime_277,h277,prime_1979147,h1979147,True.intro⟩

theorem prime_1013 : Nat.Prime 1013 := by
  decide +kernel

theorem prime_229 : Nat.Prime 229 := by
  decide +kernel

theorem prime_3079 : Nat.Prime 3079 := by
  decide +kernel

theorem prime_148069111 : Nat.Prime 148069111 := by
  apply prime_of_checked 148069111 7 [2,3,5,7,229,3079] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 148069111)^((148069111-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 148069111)^((148069111-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 148069111)^((148069111-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 148069111)^((148069111-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (7 : ZMod 148069111)^((148069111-1)/229)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3079 : (7 : ZMod 148069111)^((148069111-1)/3079)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_229,h229,prime_3079,h3079,True.intro⟩

theorem prime_2999880188861 : Nat.Prime 2999880188861 := by
  apply prime_of_checked 2999880188861 2 [2,2,5,1013,148069111] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999880188861)^((2999880188861-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999880188861)^((2999880188861-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1013 : (2 : ZMod 2999880188861)^((2999880188861-1)/1013)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h148069111 : (2 : ZMod 2999880188861)^((2999880188861-1)/148069111)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_1013,h1013,prime_148069111,h148069111,True.intro⟩

theorem prime_12517 : Nat.Prime 12517 := by
  apply prime_of_checked 12517 6 [2,2,3,7,149] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 12517)^((12517-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 12517)^((12517-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 12517)^((12517-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (6 : ZMod 12517)^((12517-1)/149)≠1 := power_ne_one [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_149,h149,True.intro⟩

theorem prime_1129 : Nat.Prime 1129 := by
  decide +kernel

theorem prime_982231 : Nat.Prime 982231 := by
  apply prime_of_checked 982231 3 [2,3,5,29,1129] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 982231)^((982231-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 982231)^((982231-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 982231)^((982231-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 982231)^((982231-1)/29)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1129 : (3 : ZMod 982231)^((982231-1)/1129)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_29,h29,prime_1129,h1129,True.intro⟩

theorem prime_2999878844189 : Nat.Prime 2999878844189 := by
  apply prime_of_checked 2999878844189 2 [2,2,61,12517,982231] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999878844189)^((2999878844189-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2999878844189)^((2999878844189-1)/61)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12517 : (2 : ZMod 2999878844189)^((2999878844189-1)/12517)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h982231 : (2 : ZMod 2999878844189)^((2999878844189-1)/982231)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_61,h61,prime_12517,h12517,prime_982231,h982231,True.intro⟩

theorem prime_36473 : Nat.Prime 36473 := by
  apply prime_of_checked 36473 3 [2,2,2,47,97] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 36473)^((36473-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 36473)^((36473-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 36473)^((36473-1)/97)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_47,h47,prime_97,h97,True.intro⟩

theorem prime_218839 : Nat.Prime 218839 := by
  apply prime_of_checked 218839 6 [2,3,36473] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 218839)^((218839-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 218839)^((218839-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36473 : (6 : ZMod 218839)^((218839-1)/36473)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_36473,h36473,True.intro⟩

theorem prime_489553 : Nat.Prime 489553 := by
  apply prime_of_checked 489553 5 [2,2,2,2,3,7,31,47] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 489553)^((489553-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 489553)^((489553-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 489553)^((489553-1)/7)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 489553)^((489553-1)/31)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 489553)^((489553-1)/47)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_31,h31,prime_47,h47,True.intro⟩

theorem prime_2999732091077 : Nat.Prime 2999732091077 := by
  apply prime_of_checked 2999732091077 2 [2,2,7,218839,489553] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999732091077)^((2999732091077-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999732091077)^((2999732091077-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h218839 : (2 : ZMod 2999732091077)^((2999732091077-1)/218839)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h489553 : (2 : ZMod 2999732091077)^((2999732091077-1)/489553)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_218839,h218839,prime_489553,h489553,True.intro⟩

theorem prime_2801 : Nat.Prime 2801 := by
  decide +kernel

theorem prime_9562057 : Nat.Prime 9562057 := by
  apply prime_of_checked 9562057 5 [2,2,2,3,7,7,47,173] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 9562057)^((9562057-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 9562057)^((9562057-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 9562057)^((9562057-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 9562057)^((9562057-1)/47)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (5 : ZMod 9562057)^((9562057-1)/173)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_47,h47,prime_173,h173,True.intro⟩

theorem prime_267737597 : Nat.Prime 267737597 := by
  apply prime_of_checked 267737597 2 [2,2,7,9562057] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 267737597)^((267737597-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 267737597)^((267737597-1)/7)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9562057 : (2 : ZMod 267737597)^((267737597-1)/9562057)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_9562057,h9562057,True.intro⟩

theorem prime_2999732036789 : Nat.Prime 2999732036789 := by
  apply prime_of_checked 2999732036789 2 [2,2,2801,267737597] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999732036789)^((2999732036789-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2801 : (2 : ZMod 2999732036789)^((2999732036789-1)/2801)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h267737597 : (2 : ZMod 2999732036789)^((2999732036789-1)/267737597)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2801,h2801,prime_267737597,h267737597,True.intro⟩

theorem prime_5638593889 : Nat.Prime 5638593889 := by
  apply prime_of_checked 5638593889 7 [2,2,2,2,2,3,3,23,29,149,197] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 5638593889)^((5638593889-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5638593889)^((5638593889-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 5638593889)^((5638593889-1)/23)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 5638593889)^((5638593889-1)/29)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (7 : ZMod 5638593889)^((5638593889-1)/149)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (7 : ZMod 5638593889)^((5638593889-1)/197)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_23,h23,prime_29,h29,prime_149,h149,prime_197,h197,True.intro⟩

theorem prime_2999731948949 : Nat.Prime 2999731948949 := by
  apply prime_of_checked 2999731948949 2 [2,2,7,19,5638593889] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999731948949)^((2999731948949-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999731948949)^((2999731948949-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999731948949)^((2999731948949-1)/19)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5638593889 : (2 : ZMod 2999731948949)^((2999731948949-1)/5638593889)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_19,h19,prime_5638593889,h5638593889,True.intro⟩

theorem prime_102293 : Nat.Prime 102293 := by
  apply prime_of_checked 102293 2 [2,2,107,239] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 102293)^((102293-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 102293)^((102293-1)/107)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 102293)^((102293-1)/239)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_107,h107,prime_239,h239,True.intro⟩

theorem prime_2447 : Nat.Prime 2447 := by
  decide +kernel

theorem prime_1047317 : Nat.Prime 1047317 := by
  apply prime_of_checked 1047317 2 [2,2,107,2447] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1047317)^((1047317-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 1047317)^((1047317-1)/107)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2447 : (2 : ZMod 1047317)^((1047317-1)/2447)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_107,h107,prime_2447,h2447,True.intro⟩

theorem prime_2999729540669 : Nat.Prime 2999729540669 := by
  apply prime_of_checked 2999729540669 2 [2,2,7,102293,1047317] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,false,false,true,true,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999729540669)^((2999729540669-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999729540669)^((2999729540669-1)/7)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h102293 : (2 : ZMod 2999729540669)^((2999729540669-1)/102293)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1047317 : (2 : ZMod 2999729540669)^((2999729540669-1)/1047317)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_102293,h102293,prime_1047317,h1047317,True.intro⟩

theorem prime_167 : Nat.Prime 167 := by
  decide +kernel

theorem prime_1579 : Nat.Prime 1579 := by
  decide +kernel

theorem prime_22571 : Nat.Prime 22571 := by
  apply prime_of_checked 22571 6 [2,5,37,61] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 22571)^((22571-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 22571)^((22571-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 22571)^((22571-1)/37)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 22571)^((22571-1)/61)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_37,h37,prime_61,h61,True.intro⟩

end A154258.FourthWindowPrimes
