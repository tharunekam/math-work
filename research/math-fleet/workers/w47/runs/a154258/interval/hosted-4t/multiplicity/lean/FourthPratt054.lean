import KernelPratt
import FourthPratt001
import FourthPratt002
import FourthPratt053
import FourthPratt023
import FourthPratt046
import FourthPratt003
import FourthPratt017
import FourthPratt004
import FourthPratt032
import FourthPratt005
import FourthPratt042
import FourthPratt013
import FourthPratt024
import FourthPratt045

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2735569489463 : Nat.Prime 2735569489463 := by
  apply prime_of_checked 2735569489463 5 [2,37,607,1187,51307] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2735569489463)^((2735569489463-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2735569489463)^((2735569489463-1)/37)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h607 : (5 : ZMod 2735569489463)^((2735569489463-1)/607)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1187 : (5 : ZMod 2735569489463)^((2735569489463-1)/1187)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h51307 : (5 : ZMod 2735569489463)^((2735569489463-1)/51307)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_607,h607,prime_1187,h1187,prime_51307,h51307,True.intro⟩

theorem prime_313153 : Nat.Prime 313153 := by
  apply prime_of_checked 313153 10 [2,2,2,2,2,2,3,7,233] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 313153)^((313153-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 313153)^((313153-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 313153)^((313153-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (10 : ZMod 313153)^((313153-1)/233)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_233,h233,True.intro⟩

theorem prime_45497 : Nat.Prime 45497 := by
  apply prime_of_checked 45497 3 [2,2,2,11,11,47] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 45497)^((45497-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 45497)^((45497-1)/11)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 45497)^((45497-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_11,h11,prime_47,h47,True.intro⟩

theorem prime_363977 : Nat.Prime 363977 := by
  apply prime_of_checked 363977 3 [2,2,2,45497] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 363977)^((363977-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45497 : (3 : ZMod 363977)^((363977-1)/45497)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_45497,h45497,True.intro⟩

theorem prime_227960978963 : Nat.Prime 227960978963 := by
  apply prime_of_checked 227960978963 2 [2,313153,363977] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 227960978963)^((227960978963-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h313153 : (2 : ZMod 227960978963)^((227960978963-1)/313153)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h363977 : (2 : ZMod 227960978963)^((227960978963-1)/363977)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_313153,h313153,prime_363977,h363977,True.intro⟩

theorem prime_455921957927 : Nat.Prime 455921957927 := by
  apply prime_of_checked 455921957927 5 [2,227960978963] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 455921957927)^((455921957927-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h227960978963 : (5 : ZMod 455921957927)^((455921957927-1)/227960978963)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_227960978963,h227960978963,True.intro⟩

theorem prime_2735531747563 : Nat.Prime 2735531747563 := by
  apply prime_of_checked 2735531747563 2 [2,3,455921957927] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735531747563)^((2735531747563-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2735531747563)^((2735531747563-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h455921957927 : (2 : ZMod 2735531747563)^((2735531747563-1)/455921957927)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_455921957927,h455921957927,True.intro⟩

theorem prime_2969 : Nat.Prime 2969 := by
  decide +kernel

theorem prime_15233 : Nat.Prime 15233 := by
  apply prime_of_checked 15233 3 [2,2,2,2,2,2,2,7,17] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 15233)^((15233-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 15233)^((15233-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 15233)^((15233-1)/17)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_17,h17,True.intro⟩

theorem prime_30467 : Nat.Prime 30467 := by
  apply prime_of_checked 30467 2 [2,15233] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 30467)^((30467-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15233 : (2 : ZMod 30467)^((30467-1)/15233)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_15233,h15233,True.intro⟩

theorem prime_39077217937 : Nat.Prime 39077217937 := by
  apply prime_of_checked 39077217937 5 [2,2,2,2,3,3,3,2969,30467] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 39077217937)^((39077217937-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 39077217937)^((39077217937-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2969 : (5 : ZMod 39077217937)^((39077217937-1)/2969)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h30467 : (5 : ZMod 39077217937)^((39077217937-1)/30467)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_2969,h2969,prime_30467,h30467,True.intro⟩

theorem prime_2735405255591 : Nat.Prime 2735405255591 := by
  apply prime_of_checked 2735405255591 7 [2,5,7,39077217937] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2735405255591)^((2735405255591-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2735405255591)^((2735405255591-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 2735405255591)^((2735405255591-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h39077217937 : (7 : ZMod 2735405255591)^((2735405255591-1)/39077217937)≠1 := power_ne_one [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_39077217937,h39077217937,True.intro⟩

theorem prime_2938021 : Nat.Prime 2938021 := by
  apply prime_of_checked 2938021 10 [2,2,3,5,23,2129] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2938021)^((2938021-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2938021)^((2938021-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 2938021)^((2938021-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 2938021)^((2938021-1)/23)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2129 : (10 : ZMod 2938021)^((2938021-1)/2129)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_23,h23,prime_2129,h2129,True.intro⟩

theorem prime_2733734523829 : Nat.Prime 2733734523829 := by
  apply prime_of_checked 2733734523829 6 [2,2,3,7,11,19,53,2938021] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2733734523829)^((2733734523829-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2733734523829)^((2733734523829-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2733734523829)^((2733734523829-1)/7)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 2733734523829)^((2733734523829-1)/11)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 2733734523829)^((2733734523829-1)/19)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (6 : ZMod 2733734523829)^((2733734523829-1)/53)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2938021 : (6 : ZMod 2733734523829)^((2733734523829-1)/2938021)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_11,h11,prime_19,h19,prime_53,h53,prime_2938021,h2938021,True.intro⟩

theorem prime_21493 : Nat.Prime 21493 := by
  apply prime_of_checked 21493 2 [2,2,3,3,3,199] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 21493)^((21493-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 21493)^((21493-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 21493)^((21493-1)/199)≠1 := power_ne_one [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_199,h199,True.intro⟩

theorem prime_128959 : Nat.Prime 128959 := by
  apply prime_of_checked 128959 3 [2,3,21493] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 128959)^((128959-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 128959)^((128959-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21493 : (3 : ZMod 128959)^((128959-1)/21493)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_21493,h21493,True.intro⟩

theorem prime_278321 : Nat.Prime 278321 := by
  apply prime_of_checked 278321 15 [2,2,2,2,5,7,7,71] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 278321)^((278321-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 278321)^((278321-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 278321)^((278321-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (15 : ZMod 278321)^((278321-1)/71)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_7,h7,prime_71,h71,True.intro⟩

theorem prime_10576199 : Nat.Prime 10576199 := by
  apply prime_of_checked 10576199 7 [2,19,278321] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 10576199)^((10576199-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 10576199)^((10576199-1)/19)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h278321 : (7 : ZMod 10576199)^((10576199-1)/278321)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_278321,h278321,True.intro⟩

theorem prime_2727792093683 : Nat.Prime 2727792093683 := by
  apply prime_of_checked 2727792093683 2 [2,128959,10576199] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2727792093683)^((2727792093683-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h128959 : (2 : ZMod 2727792093683)^((2727792093683-1)/128959)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10576199 : (2 : ZMod 2727792093683)^((2727792093683-1)/10576199)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_128959,h128959,prime_10576199,h10576199,True.intro⟩

theorem prime_2381 : Nat.Prime 2381 := by
  decide +kernel

theorem prime_3019109 : Nat.Prime 3019109 := by
  apply prime_of_checked 3019109 2 [2,2,317,2381] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3019109)^((3019109-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (2 : ZMod 3019109)^((3019109-1)/317)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2381 : (2 : ZMod 3019109)^((3019109-1)/2381)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_317,h317,prime_2381,h2381,True.intro⟩

theorem prime_42267527 : Nat.Prime 42267527 := by
  apply prime_of_checked 42267527 5 [2,7,3019109] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 42267527)^((42267527-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 42267527)^((42267527-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3019109 : (5 : ZMod 42267527)^((42267527-1)/3019109)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_3019109,h3019109,True.intro⟩

theorem prime_2595986973287 : Nat.Prime 2595986973287 := by
  apply prime_of_checked 2595986973287 5 [2,7,41,107,42267527] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2595986973287)^((2595986973287-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2595986973287)^((2595986973287-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2595986973287)^((2595986973287-1)/41)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 2595986973287)^((2595986973287-1)/107)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h42267527 : (5 : ZMod 2595986973287)^((2595986973287-1)/42267527)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_41,h41,prime_107,h107,prime_42267527,h42267527,True.intro⟩

theorem prime_470521 : Nat.Prime 470521 := by
  apply prime_of_checked 470521 11 [2,2,2,3,3,5,1307] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 470521)^((470521-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 470521)^((470521-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 470521)^((470521-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1307 : (11 : ZMod 470521)^((470521-1)/1307)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_1307,h1307,True.intro⟩

theorem prime_4637 : Nat.Prime 4637 := by
  decide +kernel

theorem prime_1279813 : Nat.Prime 1279813 := by
  apply prime_of_checked 1279813 11 [2,2,3,23,4637] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1279813)^((1279813-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1279813)^((1279813-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 1279813)^((1279813-1)/23)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4637 : (11 : ZMod 1279813)^((1279813-1)/4637)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_23,h23,prime_4637,h4637,True.intro⟩

theorem prime_2408715570293 : Nat.Prime 2408715570293 := by
  apply prime_of_checked 2408715570293 2 [2,2,470521,1279813] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2408715570293)^((2408715570293-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h470521 : (2 : ZMod 2408715570293)^((2408715570293-1)/470521)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1279813 : (2 : ZMod 2408715570293)^((2408715570293-1)/1279813)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_470521,h470521,prime_1279813,h1279813,True.intro⟩

theorem prime_16184911 : Nat.Prime 16184911 := by
  apply prime_of_checked 16184911 6 [2,3,5,7,37,2083] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 16184911)^((16184911-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 16184911)^((16184911-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 16184911)^((16184911-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 16184911)^((16184911-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 16184911)^((16184911-1)/37)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2083 : (6 : ZMod 16184911)^((16184911-1)/2083)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_37,h37,prime_2083,h2083,True.intro⟩

theorem prime_2043280274107 : Nat.Prime 2043280274107 := by
  apply prime_of_checked 2043280274107 3 [2,3,53,397,16184911] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2043280274107)^((2043280274107-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2043280274107)^((2043280274107-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 2043280274107)^((2043280274107-1)/53)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (3 : ZMod 2043280274107)^((2043280274107-1)/397)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16184911 : (3 : ZMod 2043280274107)^((2043280274107-1)/16184911)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_53,h53,prime_397,h397,prime_16184911,h16184911,True.intro⟩

theorem prime_41051 : Nat.Prime 41051 := by
  apply prime_of_checked 41051 2 [2,5,5,821] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 41051)^((41051-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 41051)^((41051-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h821 : (2 : ZMod 41051)^((41051-1)/821)≠1 := power_ne_one [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_821,h821,True.intro⟩

theorem prime_6481 : Nat.Prime 6481 := by
  decide +kernel

theorem prime_622177 : Nat.Prime 622177 := by
  apply prime_of_checked 622177 11 [2,2,2,2,2,3,6481] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 622177)^((622177-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 622177)^((622177-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6481 : (11 : ZMod 622177)^((622177-1)/6481)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_6481,h6481,True.intro⟩

theorem prime_2488709 : Nat.Prime 2488709 := by
  apply prime_of_checked 2488709 2 [2,2,622177] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2488709)^((2488709-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h622177 : (2 : ZMod 2488709)^((2488709-1)/622177)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_622177,h622177,True.intro⟩

theorem prime_4977419 : Nat.Prime 4977419 := by
  apply prime_of_checked 4977419 2 [2,2488709] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4977419)^((4977419-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2488709 : (2 : ZMod 4977419)^((4977419-1)/2488709)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2488709,h2488709,True.intro⟩

theorem prime_2043280273691 : Nat.Prime 2043280273691 := by
  apply prime_of_checked 2043280273691 2 [2,5,41051,4977419] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2043280273691)^((2043280273691-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2043280273691)^((2043280273691-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41051 : (2 : ZMod 2043280273691)^((2043280273691-1)/41051)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4977419 : (2 : ZMod 2043280273691)^((2043280273691-1)/4977419)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_41051,h41051,prime_4977419,h4977419,True.intro⟩

theorem prime_1031 : Nat.Prime 1031 := by
  decide +kernel

end A154258.FourthWindowPrimes
