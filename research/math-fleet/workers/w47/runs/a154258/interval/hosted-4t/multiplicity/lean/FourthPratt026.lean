import KernelPratt
import FourthPratt001
import FourthPratt025
import FourthPratt009
import FourthPratt006
import FourthPratt008
import FourthPratt011
import FourthPratt005
import FourthPratt003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_7294141 : Nat.Prime 7294141 := by
  apply prime_of_checked 7294141 11 [2,2,3,3,5,7,7,827] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 7294141)^((7294141-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 7294141)^((7294141-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 7294141)^((7294141-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 7294141)^((7294141-1)/7)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (11 : ZMod 7294141)^((7294141-1)/827)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_7,h7,prime_827,h827,True.intro⟩

theorem prime_2991400165511 : Nat.Prime 2991400165511 := by
  apply prime_of_checked 2991400165511 7 [2,5,41011,7294141] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2991400165511)^((2991400165511-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2991400165511)^((2991400165511-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41011 : (7 : ZMod 2991400165511)^((2991400165511-1)/41011)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7294141 : (7 : ZMod 2991400165511)^((2991400165511-1)/7294141)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_41011,h41011,prime_7294141,h7294141,True.intro⟩

theorem prime_449 : Nat.Prime 449 := by
  decide +kernel

theorem prime_3833 : Nat.Prime 3833 := by
  decide +kernel

theorem prime_10746030149 : Nat.Prime 10746030149 := by
  apply prime_of_checked 10746030149 2 [2,2,7,223,449,3833] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10746030149)^((10746030149-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 10746030149)^((10746030149-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 10746030149)^((10746030149-1)/223)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h449 : (2 : ZMod 10746030149)^((10746030149-1)/449)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3833 : (2 : ZMod 10746030149)^((10746030149-1)/3833)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_223,h223,prime_449,h449,prime_3833,h3833,True.intro⟩

theorem prime_2987396381423 : Nat.Prime 2987396381423 := by
  apply prime_of_checked 2987396381423 5 [2,139,10746030149] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2987396381423)^((2987396381423-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 2987396381423)^((2987396381423-1)/139)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10746030149 : (5 : ZMod 2987396381423)^((2987396381423-1)/10746030149)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_139,h139,prime_10746030149,h10746030149,True.intro⟩

theorem prime_10831243 : Nat.Prime 10831243 := by
  apply prime_of_checked 10831243 3 [2,3,229,7883] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 10831243)^((10831243-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10831243)^((10831243-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (3 : ZMod 10831243)^((10831243-1)/229)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7883 : (3 : ZMod 10831243)^((10831243-1)/7883)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_229,h229,prime_7883,h7883,True.intro⟩

theorem prime_51470066737 : Nat.Prime 51470066737 := by
  apply prime_of_checked 51470066737 5 [2,2,2,2,3,3,3,11,10831243] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 51470066737)^((51470066737-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 51470066737)^((51470066737-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 51470066737)^((51470066737-1)/11)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10831243 : (5 : ZMod 51470066737)^((51470066737-1)/10831243)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_11,h11,prime_10831243,h10831243,True.intro⟩

theorem prime_2985263870747 : Nat.Prime 2985263870747 := by
  apply prime_of_checked 2985263870747 2 [2,29,51470066737] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985263870747)^((2985263870747-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 2985263870747)^((2985263870747-1)/29)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h51470066737 : (2 : ZMod 2985263870747)^((2985263870747-1)/51470066737)≠1 := power_ne_one [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_51470066737,h51470066737,True.intro⟩

theorem prime_22483 : Nat.Prime 22483 := by
  apply prime_of_checked 22483 2 [2,3,3,1249] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 22483)^((22483-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 22483)^((22483-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1249 : (2 : ZMod 22483)^((22483-1)/1249)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_1249,h1249,True.intro⟩

theorem prime_23697083 : Nat.Prime 23697083 := by
  apply prime_of_checked 23697083 2 [2,17,31,22483] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 23697083)^((23697083-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 23697083)^((23697083-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 23697083)^((23697083-1)/31)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22483 : (2 : ZMod 23697083)^((23697083-1)/22483)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_31,h31,prime_22483,h22483,True.intro⟩

theorem prime_142182499 : Nat.Prime 142182499 := by
  apply prime_of_checked 142182499 2 [2,3,23697083] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 142182499)^((142182499-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 142182499)^((142182499-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23697083 : (2 : ZMod 142182499)^((142182499-1)/23697083)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23697083,h23697083,True.intro⟩

theorem prime_8246584943 : Nat.Prime 8246584943 := by
  apply prime_of_checked 8246584943 5 [2,29,142182499] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 8246584943)^((8246584943-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 8246584943)^((8246584943-1)/29)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h142182499 : (5 : ZMod 8246584943)^((8246584943-1)/142182499)≠1 := power_ne_one [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_142182499,h142182499,True.intro⟩

theorem prime_2985263749367 : Nat.Prime 2985263749367 := by
  apply prime_of_checked 2985263749367 5 [2,181,8246584943] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2985263749367)^((2985263749367-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 2985263749367)^((2985263749367-1)/181)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8246584943 : (5 : ZMod 2985263749367)^((2985263749367-1)/8246584943)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_181,h181,prime_8246584943,h8246584943,True.intro⟩

theorem prime_3347 : Nat.Prime 3347 := by
  decide +kernel

theorem prime_9391 : Nat.Prime 9391 := by
  decide +kernel

theorem prime_995447 : Nat.Prime 995447 := by
  apply prime_of_checked 995447 5 [2,53,9391] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 995447)^((995447-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 995447)^((995447-1)/53)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9391 : (5 : ZMod 995447)^((995447-1)/9391)≠1 := power_ne_one [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_53,h53,prime_9391,h9391,True.intro⟩

theorem prime_13936259 : Nat.Prime 13936259 := by
  apply prime_of_checked 13936259 2 [2,7,995447] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 13936259)^((13936259-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 13936259)^((13936259-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h995447 : (2 : ZMod 13936259)^((13936259-1)/995447)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_995447,h995447,True.intro⟩

theorem prime_2985258167873 : Nat.Prime 2985258167873 := by
  apply prime_of_checked 2985258167873 3 [2,2,2,2,2,2,3347,13936259] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2985258167873)^((2985258167873-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3347 : (3 : ZMod 2985258167873)^((2985258167873-1)/3347)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13936259 : (3 : ZMod 2985258167873)^((2985258167873-1)/13936259)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3347,h3347,prime_13936259,h13936259,True.intro⟩

theorem prime_23053 : Nat.Prime 23053 := by
  apply prime_of_checked 23053 2 [2,2,3,17,113] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 23053)^((23053-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 23053)^((23053-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 23053)^((23053-1)/17)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 23053)^((23053-1)/113)≠1 := power_ne_one [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_113,h113,True.intro⟩

theorem prime_14197 : Nat.Prime 14197 := by
  apply prime_of_checked 14197 11 [2,2,3,7,13,13] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 14197)^((14197-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 14197)^((14197-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 14197)^((14197-1)/7)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 14197)^((14197-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_13,h13,True.intro⟩

theorem prime_567881 : Nat.Prime 567881 := by
  apply prime_of_checked 567881 6 [2,2,2,5,14197] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 567881)^((567881-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 567881)^((567881-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14197 : (6 : ZMod 567881)^((567881-1)/14197)≠1 := power_ne_one [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_14197,h14197,True.intro⟩

theorem prime_21579479 : Nat.Prime 21579479 := by
  apply prime_of_checked 21579479 11 [2,19,567881] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 21579479)^((21579479-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 21579479)^((21579479-1)/19)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h567881 : (11 : ZMod 21579479)^((21579479-1)/567881)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_567881,h567881,True.intro⟩

theorem prime_2984830376323 : Nat.Prime 2984830376323 := by
  apply prime_of_checked 2984830376323 2 [2,3,23053,21579479] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2984830376323)^((2984830376323-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2984830376323)^((2984830376323-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23053 : (2 : ZMod 2984830376323)^((2984830376323-1)/23053)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21579479 : (2 : ZMod 2984830376323)^((2984830376323-1)/21579479)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23053,h23053,prime_21579479,h21579479,True.intro⟩

theorem prime_1759 : Nat.Prime 1759 := by
  decide +kernel

theorem prime_1123 : Nat.Prime 1123 := by
  decide +kernel

theorem prime_51659 : Nat.Prime 51659 := by
  apply prime_of_checked 51659 2 [2,23,1123] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 51659)^((51659-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 51659)^((51659-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1123 : (2 : ZMod 51659)^((51659-1)/1123)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_1123,h1123,True.intro⟩

theorem prime_103319 : Nat.Prime 103319 := by
  apply prime_of_checked 103319 13 [2,51659] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 103319)^((103319-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h51659 : (13 : ZMod 103319)^((103319-1)/51659)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_51659,h51659,True.intro⟩

theorem prime_206639 : Nat.Prime 206639 := by
  apply prime_of_checked 206639 11 [2,103319] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 206639)^((206639-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103319 : (11 : ZMod 206639)^((206639-1)/103319)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_103319,h103319,True.intro⟩

theorem prime_23556847 : Nat.Prime 23556847 := by
  apply prime_of_checked 23556847 5 [2,3,19,206639] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 23556847)^((23556847-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23556847)^((23556847-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 23556847)^((23556847-1)/19)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h206639 : (5 : ZMod 23556847)^((23556847-1)/206639)≠1 := power_ne_one [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_206639,h206639,True.intro⟩

theorem prime_2983427558857 : Nat.Prime 2983427558857 := by
  apply prime_of_checked 2983427558857 5 [2,2,2,3,3,1759,23556847] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2983427558857)^((2983427558857-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2983427558857)^((2983427558857-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1759 : (5 : ZMod 2983427558857)^((2983427558857-1)/1759)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23556847 : (5 : ZMod 2983427558857)^((2983427558857-1)/23556847)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_1759,h1759,prime_23556847,h23556847,True.intro⟩

theorem prime_16993 : Nat.Prime 16993 := by
  apply prime_of_checked 16993 10 [2,2,2,2,2,3,3,59] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 16993)^((16993-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 16993)^((16993-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (10 : ZMod 16993)^((16993-1)/59)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_59,h59,True.intro⟩

theorem prime_2243077 : Nat.Prime 2243077 := by
  apply prime_of_checked 2243077 2 [2,2,3,11,16993] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2243077)^((2243077-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2243077)^((2243077-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2243077)^((2243077-1)/11)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16993 : (2 : ZMod 2243077)^((2243077-1)/16993)≠1 := power_ne_one [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_16993,h16993,True.intro⟩

theorem prime_62806157 : Nat.Prime 62806157 := by
  apply prime_of_checked 62806157 2 [2,2,7,2243077] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 62806157)^((62806157-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 62806157)^((62806157-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2243077 : (2 : ZMod 62806157)^((62806157-1)/2243077)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_2243077,h2243077,True.intro⟩

theorem prime_1632960083 : Nat.Prime 1632960083 := by
  apply prime_of_checked 1632960083 2 [2,13,62806157] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1632960083)^((1632960083-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1632960083)^((1632960083-1)/13)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h62806157 : (2 : ZMod 1632960083)^((1632960083-1)/62806157)≠1 := power_ne_one [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_62806157,h62806157,True.intro⟩

theorem prime_2981785111559 : Nat.Prime 2981785111559 := by
  apply prime_of_checked 2981785111559 11 [2,11,83,1632960083] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2981785111559)^((2981785111559-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2981785111559)^((2981785111559-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (11 : ZMod 2981785111559)^((2981785111559-1)/83)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1632960083 : (11 : ZMod 2981785111559)^((2981785111559-1)/1632960083)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_83,h83,prime_1632960083,h1632960083,True.intro⟩

theorem prime_3319 : Nat.Prime 3319 := by
  decide +kernel

theorem prime_157 : Nat.Prime 157 := by
  decide +kernel

theorem prime_145069 : Nat.Prime 145069 := by
  apply prime_of_checked 145069 6 [2,2,3,7,11,157] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 145069)^((145069-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 145069)^((145069-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 145069)^((145069-1)/7)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 145069)^((145069-1)/11)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (6 : ZMod 145069)^((145069-1)/157)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_11,h11,prime_157,h157,True.intro⟩

theorem prime_1740829 : Nat.Prime 1740829 := by
  apply prime_of_checked 1740829 2 [2,2,3,145069] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1740829)^((1740829-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1740829)^((1740829-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h145069 : (2 : ZMod 1740829)^((1740829-1)/145069)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_145069,h145069,True.intro⟩

end A154258.FourthWindowPrimes
