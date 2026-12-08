import KernelPratt
import FourthPratt001
import FourthPratt008
import FourthPratt005
import FourthPratt003
import FourthPratt006
import FourthPratt002
import FourthPratt004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_749928652579 : Nat.Prime 749928652579 := by
  apply prime_of_checked 749928652579 2 [2,3,3,7,167,1579,22571] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 749928652579)^((749928652579-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 749928652579)^((749928652579-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 749928652579)^((749928652579-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 749928652579)^((749928652579-1)/167)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1579 : (2 : ZMod 749928652579)^((749928652579-1)/1579)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h22571 : (2 : ZMod 749928652579)^((749928652579-1)/22571)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_167,h167,prime_1579,h1579,prime_22571,h22571,True.intro⟩

theorem prime_2999714610317 : Nat.Prime 2999714610317 := by
  apply prime_of_checked 2999714610317 2 [2,2,749928652579] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999714610317)^((2999714610317-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h749928652579 : (2 : ZMod 2999714610317)^((2999714610317-1)/749928652579)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_749928652579,h749928652579,True.intro⟩

theorem prime_263 : Nat.Prime 263 := by
  decide +kernel

theorem prime_711679 : Nat.Prime 711679 := by
  apply prime_of_checked 711679 15 [2,3,11,41,263] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 711679)^((711679-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 711679)^((711679-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (15 : ZMod 711679)^((711679-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (15 : ZMod 711679)^((711679-1)/41)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (15 : ZMod 711679)^((711679-1)/263)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_41,h41,prime_263,h263,True.intro⟩

theorem prime_2999623079867 : Nat.Prime 2999623079867 := by
  apply prime_of_checked 2999623079867 2 [2,7,163,1847,711679] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999623079867)^((2999623079867-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999623079867)^((2999623079867-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 2999623079867)^((2999623079867-1)/163)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1847 : (2 : ZMod 2999623079867)^((2999623079867-1)/1847)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h711679 : (2 : ZMod 2999623079867)^((2999623079867-1)/711679)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_163,h163,prime_1847,h1847,prime_711679,h711679,True.intro⟩

theorem prime_1721 : Nat.Prime 1721 := by
  decide +kernel

theorem prime_7644389 : Nat.Prime 7644389 := by
  apply prime_of_checked 7644389 2 [2,2,89,109,197] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7644389)^((7644389-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 7644389)^((7644389-1)/89)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 7644389)^((7644389-1)/109)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 7644389)^((7644389-1)/197)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_89,h89,prime_109,h109,prime_197,h197,True.intro⟩

theorem prime_2999566510933 : Nat.Prime 2999566510933 := by
  apply prime_of_checked 2999566510933 13 [2,2,3,19,1721,7644389] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999566510933)^((2999566510933-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999566510933)^((2999566510933-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 2999566510933)^((2999566510933-1)/19)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1721 : (13 : ZMod 2999566510933)^((2999566510933-1)/1721)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7644389 : (13 : ZMod 2999566510933)^((2999566510933-1)/7644389)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_1721,h1721,prime_7644389,h7644389,True.intro⟩

theorem prime_151 : Nat.Prime 151 := by
  decide +kernel

theorem prime_57906689 : Nat.Prime 57906689 := by
  apply prime_of_checked 57906689 3 [2,2,2,2,2,2,2,2,2,7,107,151] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 57906689)^((57906689-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 57906689)^((57906689-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 57906689)^((57906689-1)/107)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 57906689)^((57906689-1)/151)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_107,h107,prime_151,h151,True.intro⟩

theorem prime_2999566490201 : Nat.Prime 2999566490201 := by
  apply prime_of_checked 2999566490201 3 [2,2,2,5,5,7,37,57906689] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999566490201)^((2999566490201-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2999566490201)^((2999566490201-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2999566490201)^((2999566490201-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 2999566490201)^((2999566490201-1)/37)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h57906689 : (3 : ZMod 2999566490201)^((2999566490201-1)/57906689)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_37,h37,prime_57906689,h57906689,True.intro⟩

theorem prime_23491907 : Nat.Prime 23491907 := by
  apply prime_of_checked 23491907 2 [2,89,271,487] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 23491907)^((23491907-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 23491907)^((23491907-1)/89)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 23491907)^((23491907-1)/271)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h487 : (2 : ZMod 23491907)^((23491907-1)/487)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_89,h89,prime_271,h271,prime_487,h487,True.intro⟩

theorem prime_328886699 : Nat.Prime 328886699 := by
  apply prime_of_checked 328886699 2 [2,7,23491907] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 328886699)^((328886699-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 328886699)^((328886699-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23491907 : (2 : ZMod 328886699)^((328886699-1)/23491907)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_23491907,h23491907,True.intro⟩

theorem prime_2631093593 : Nat.Prime 2631093593 := by
  apply prime_of_checked 2631093593 3 [2,2,2,328886699] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2631093593)^((2631093593-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h328886699 : (3 : ZMod 2631093593)^((2631093593-1)/328886699)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_328886699,h328886699,True.intro⟩

theorem prime_2999446696021 : Nat.Prime 2999446696021 := by
  apply prime_of_checked 2999446696021 2 [2,2,3,5,19,2631093593] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999446696021)^((2999446696021-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999446696021)^((2999446696021-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999446696021)^((2999446696021-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999446696021)^((2999446696021-1)/19)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2631093593 : (2 : ZMod 2999446696021)^((2999446696021-1)/2631093593)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_19,h19,prime_2631093593,h2631093593,True.intro⟩

theorem prime_223 : Nat.Prime 223 := by
  decide +kernel

theorem prime_16437331 : Nat.Prime 16437331 := by
  apply prime_of_checked 16437331 7 [2,3,3,3,3,5,7,13,223] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 16437331)^((16437331-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 16437331)^((16437331-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 16437331)^((16437331-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 16437331)^((16437331-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 16437331)^((16437331-1)/13)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h223 : (7 : ZMod 16437331)^((16437331-1)/223)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_13,h13,prime_223,h223,True.intro⟩

theorem prime_2999418411557 : Nat.Prime 2999418411557 := by
  apply prime_of_checked 2999418411557 2 [2,2,7,7,7,7,19,16437331] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999418411557)^((2999418411557-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999418411557)^((2999418411557-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999418411557)^((2999418411557-1)/19)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16437331 : (2 : ZMod 2999418411557)^((2999418411557-1)/16437331)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_7,h7,prime_7,h7,prime_7,h7,prime_19,h19,prime_16437331,h16437331,True.intro⟩

theorem prime_39929 : Nat.Prime 39929 := by
  apply prime_of_checked 39929 3 [2,2,2,7,23,31] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 39929)^((39929-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 39929)^((39929-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 39929)^((39929-1)/23)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 39929)^((39929-1)/31)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_23,h23,prime_31,h31,True.intro⟩

theorem prime_1756877 : Nat.Prime 1756877 := by
  apply prime_of_checked 1756877 2 [2,2,11,39929] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1756877)^((1756877-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1756877)^((1756877-1)/11)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39929 : (2 : ZMod 1756877)^((1756877-1)/39929)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_39929,h39929,True.intro⟩

theorem prime_2999178781717 : Nat.Prime 2999178781717 := by
  apply prime_of_checked 2999178781717 2 [2,2,3,13,31,353,1756877] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999178781717)^((2999178781717-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999178781717)^((2999178781717-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999178781717)^((2999178781717-1)/13)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2999178781717)^((2999178781717-1)/31)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h353 : (2 : ZMod 2999178781717)^((2999178781717-1)/353)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1756877 : (2 : ZMod 2999178781717)^((2999178781717-1)/1756877)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_31,h31,prime_353,h353,prime_1756877,h1756877,True.intro⟩

theorem prime_311 : Nat.Prime 311 := by
  decide +kernel

theorem prime_5441 : Nat.Prime 5441 := by
  decide +kernel

theorem prime_547 : Nat.Prime 547 := by
  decide +kernel

theorem prime_16411 : Nat.Prime 16411 := by
  apply prime_of_checked 16411 3 [2,3,5,547] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 16411)^((16411-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 16411)^((16411-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 16411)^((16411-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h547 : (3 : ZMod 16411)^((16411-1)/547)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_547,h547,True.intro⟩

theorem prime_98467 : Nat.Prime 98467 := by
  apply prime_of_checked 98467 3 [2,3,16411] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 98467)^((98467-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 98467)^((98467-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16411 : (3 : ZMod 98467)^((98467-1)/16411)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_16411,h16411,True.intro⟩

theorem prime_2999178585307 : Nat.Prime 2999178585307 := by
  apply prime_of_checked 2999178585307 2 [2,3,3,311,5441,98467] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999178585307)^((2999178585307-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999178585307)^((2999178585307-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 2999178585307)^((2999178585307-1)/311)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5441 : (2 : ZMod 2999178585307)^((2999178585307-1)/5441)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h98467 : (2 : ZMod 2999178585307)^((2999178585307-1)/98467)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_311,h311,prime_5441,h5441,prime_98467,h98467,True.intro⟩

theorem prime_3253 : Nat.Prime 3253 := by
  decide +kernel

theorem prime_37847 : Nat.Prime 37847 := by
  apply prime_of_checked 37847 5 [2,127,149] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 37847)^((37847-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (5 : ZMod 37847)^((37847-1)/127)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (5 : ZMod 37847)^((37847-1)/149)≠1 := power_ne_one [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_127,h127,prime_149,h149,True.intro⟩

theorem prime_1135411 : Nat.Prime 1135411 := by
  apply prime_of_checked 1135411 2 [2,3,5,37847] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1135411)^((1135411-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1135411)^((1135411-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1135411)^((1135411-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37847 : (2 : ZMod 1135411)^((1135411-1)/37847)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_37847,h37847,True.intro⟩

theorem prime_65853839 : Nat.Prime 65853839 := by
  apply prime_of_checked 65853839 7 [2,29,1135411] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 65853839)^((65853839-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 65853839)^((65853839-1)/29)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1135411 : (7 : ZMod 65853839)^((65853839-1)/1135411)≠1 := power_ne_one [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_1135411,h1135411,True.intro⟩

theorem prime_2999115535739 : Nat.Prime 2999115535739 := by
  apply prime_of_checked 2999115535739 2 [2,7,3253,65853839] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999115535739)^((2999115535739-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999115535739)^((2999115535739-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3253 : (2 : ZMod 2999115535739)^((2999115535739-1)/3253)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h65853839 : (2 : ZMod 2999115535739)^((2999115535739-1)/65853839)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_3253,h3253,prime_65853839,h65853839,True.intro⟩

theorem prime_23201 : Nat.Prime 23201 := by
  apply prime_of_checked 23201 3 [2,2,2,2,2,5,5,29] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 23201)^((23201-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 23201)^((23201-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 23201)^((23201-1)/29)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_29,h29,True.intro⟩

theorem prime_26839 : Nat.Prime 26839 := by
  apply prime_of_checked 26839 3 [2,3,3,3,7,71] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 26839)^((26839-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 26839)^((26839-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 26839)^((26839-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 26839)^((26839-1)/71)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_71,h71,True.intro⟩

theorem prime_107357 : Nat.Prime 107357 := by
  apply prime_of_checked 107357 2 [2,2,26839] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 107357)^((107357-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26839 : (2 : ZMod 107357)^((107357-1)/26839)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_26839,h26839,True.intro⟩

end A154258.FourthWindowPrimes
