import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_614279 : Nat.Prime 614279 := by
  apply prime_of_checked 614279 7 [2,7,17,29,89] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 614279)^((614279-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 614279)^((614279-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 614279)^((614279-1)/17)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 614279)^((614279-1)/29)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (7 : ZMod 614279)^((614279-1)/89)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_17,h17,prime_29,h29,prime_89,h89,True.intro⟩

theorem prime_2999999808947 : Nat.Prime 2999999808947 := by
  apply prime_of_checked 2999999808947 2 [2,7,23,29,523,614279] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999808947)^((2999999808947-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999999808947)^((2999999808947-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999999808947)^((2999999808947-1)/23)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 2999999808947)^((2999999808947-1)/29)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h523 : (2 : ZMod 2999999808947)^((2999999808947-1)/523)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h614279 : (2 : ZMod 2999999808947)^((2999999808947-1)/614279)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_23,h23,prime_29,h29,prime_523,h523,prime_614279,h614279,True.intro⟩

theorem prime_347 : Nat.Prime 347 := by
  decide +kernel

theorem prime_5417 : Nat.Prime 5417 := by
  decide +kernel

theorem prime_112781941 : Nat.Prime 112781941 := by
  apply prime_of_checked 112781941 2 [2,2,3,5,347,5417] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 112781941)^((112781941-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 112781941)^((112781941-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 112781941)^((112781941-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (2 : ZMod 112781941)^((112781941-1)/347)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5417 : (2 : ZMod 112781941)^((112781941-1)/5417)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_347,h347,prime_5417,h5417,True.intro⟩

theorem prime_1127819411 : Nat.Prime 1127819411 := by
  apply prime_of_checked 1127819411 2 [2,5,112781941] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1127819411)^((1127819411-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1127819411)^((1127819411-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h112781941 : (2 : ZMod 1127819411)^((1127819411-1)/112781941)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_112781941,h112781941,True.intro⟩

theorem prime_2999999633261 : Nat.Prime 2999999633261 := by
  apply prime_of_checked 2999999633261 2 [2,2,5,7,19,1127819411] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999633261)^((2999999633261-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999999633261)^((2999999633261-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999999633261)^((2999999633261-1)/7)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999999633261)^((2999999633261-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1127819411 : (2 : ZMod 2999999633261)^((2999999633261-1)/1127819411)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_19,h19,prime_1127819411,h1127819411,True.intro⟩

theorem prime_3221 : Nat.Prime 3221 := by
  decide +kernel

theorem prime_122399 : Nat.Prime 122399 := by
  apply prime_of_checked 122399 7 [2,19,3221] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 122399)^((122399-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 122399)^((122399-1)/19)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3221 : (7 : ZMod 122399)^((122399-1)/3221)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_3221,h3221,True.intro⟩

theorem prime_2631578501 : Nat.Prime 2631578501 := by
  apply prime_of_checked 2631578501 7 [2,2,5,5,5,43,122399] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2631578501)^((2631578501-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2631578501)^((2631578501-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 2631578501)^((2631578501-1)/43)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h122399 : (7 : ZMod 2631578501)^((2631578501-1)/122399)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_43,h43,prime_122399,h122399,True.intro⟩

theorem prime_2999999491141 : Nat.Prime 2999999491141 := by
  apply prime_of_checked 2999999491141 2 [2,2,3,5,19,2631578501] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999491141)^((2999999491141-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999491141)^((2999999491141-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999999491141)^((2999999491141-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999999491141)^((2999999491141-1)/19)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2631578501 : (2 : ZMod 2999999491141)^((2999999491141-1)/2631578501)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_19,h19,prime_2631578501,h2631578501,True.intro⟩

theorem prime_173 : Nat.Prime 173 := by
  decide +kernel

theorem prime_5657 : Nat.Prime 5657 := by
  decide +kernel

theorem prime_3041 : Nat.Prime 3041 := by
  decide +kernel

theorem prime_36493 : Nat.Prime 36493 := by
  apply prime_of_checked 36493 2 [2,2,3,3041] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 36493)^((36493-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 36493)^((36493-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3041 : (2 : ZMod 36493)^((36493-1)/3041)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3041,h3041,True.intro⟩

theorem prime_2999999173333 : Nat.Prime 2999999173333 := by
  apply prime_of_checked 2999999173333 6 [2,2,3,7,173,5657,36493] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999999173333)^((2999999173333-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2999999173333)^((2999999173333-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2999999173333)^((2999999173333-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (6 : ZMod 2999999173333)^((2999999173333-1)/173)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5657 : (6 : ZMod 2999999173333)^((2999999173333-1)/5657)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h36493 : (6 : ZMod 2999999173333)^((2999999173333-1)/36493)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_173,h173,prime_5657,h5657,prime_36493,h36493,True.intro⟩

theorem prime_181 : Nat.Prime 181 := by
  decide +kernel

theorem prime_6323 : Nat.Prime 6323 := by
  decide +kernel

theorem prime_479 : Nat.Prime 479 := by
  decide +kernel

theorem prime_11497 : Nat.Prime 11497 := by
  apply prime_of_checked 11497 7 [2,2,2,3,479] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 11497)^((11497-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 11497)^((11497-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (7 : ZMod 11497)^((11497-1)/479)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_479,h479,True.intro⟩

theorem prime_2999999173309 : Nat.Prime 2999999173309 := by
  apply prime_of_checked 2999999173309 7 [2,2,3,19,181,6323,11497] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999999173309)^((2999999173309-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999999173309)^((2999999173309-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 2999999173309)^((2999999173309-1)/19)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (7 : ZMod 2999999173309)^((2999999173309-1)/181)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6323 : (7 : ZMod 2999999173309)^((2999999173309-1)/6323)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11497 : (7 : ZMod 2999999173309)^((2999999173309-1)/11497)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_181,h181,prime_6323,h6323,prime_11497,h11497,True.intro⟩

theorem prime_3527 : Nat.Prime 3527 := by
  decide +kernel

theorem prime_1399 : Nat.Prime 1399 := by
  decide +kernel

theorem prime_4524367 : Nat.Prime 4524367 := by
  apply prime_of_checked 4524367 5 [2,3,7,7,11,1399] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 4524367)^((4524367-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4524367)^((4524367-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 4524367)^((4524367-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 4524367)^((4524367-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1399 : (5 : ZMod 4524367)^((4524367-1)/1399)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_11,h11,prime_1399,h1399,True.intro⟩

theorem prime_2999999172893 : Nat.Prime 2999999172893 := by
  apply prime_of_checked 2999999172893 2 [2,2,47,3527,4524367] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999172893)^((2999999172893-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2999999172893)^((2999999172893-1)/47)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3527 : (2 : ZMod 2999999172893)^((2999999172893-1)/3527)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4524367 : (2 : ZMod 2999999172893)^((2999999172893-1)/4524367)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_47,h47,prime_3527,h3527,prime_4524367,h4524367,True.intro⟩

theorem prime_21997 : Nat.Prime 21997 := by
  apply prime_of_checked 21997 7 [2,2,3,3,13,47] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 21997)^((21997-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 21997)^((21997-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 21997)^((21997-1)/13)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (7 : ZMod 21997)^((21997-1)/47)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_47,h47,True.intro⟩

theorem prime_107 : Nat.Prime 107 := by
  decide +kernel

theorem prime_160073 : Nat.Prime 160073 := by
  apply prime_of_checked 160073 5 [2,2,2,11,17,107] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 160073)^((160073-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 160073)^((160073-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 160073)^((160073-1)/17)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 160073)^((160073-1)/107)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_17,h17,prime_107,h107,True.intro⟩

theorem prime_2999999165413 : Nat.Prime 2999999165413 := by
  apply prime_of_checked 2999999165413 2 [2,2,3,71,21997,160073] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999165413)^((2999999165413-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999165413)^((2999999165413-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2999999165413)^((2999999165413-1)/71)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h21997 : (2 : ZMod 2999999165413)^((2999999165413-1)/21997)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h160073 : (2 : ZMod 2999999165413)^((2999999165413-1)/160073)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_71,h71,prime_21997,h21997,prime_160073,h160073,True.intro⟩

theorem prime_757 : Nat.Prime 757 := by
  decide +kernel

theorem prime_1709 : Nat.Prime 1709 := by
  decide +kernel

theorem prime_1097179 : Nat.Prime 1097179 := by
  apply prime_of_checked 1097179 2 [2,3,107,1709] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1097179)^((1097179-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1097179)^((1097179-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 1097179)^((1097179-1)/107)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1709 : (2 : ZMod 1097179)^((1097179-1)/1709)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_107,h107,prime_1709,h1709,True.intro⟩

theorem prime_2999998984837 : Nat.Prime 2999998984837 := by
  apply prime_of_checked 2999998984837 2 [2,2,3,7,43,757,1097179] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999998984837)^((2999998984837-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999998984837)^((2999998984837-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999998984837)^((2999998984837-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 2999998984837)^((2999998984837-1)/43)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h757 : (2 : ZMod 2999998984837)^((2999998984837-1)/757)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1097179 : (2 : ZMod 2999998984837)^((2999998984837-1)/1097179)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_43,h43,prime_757,h757,prime_1097179,h1097179,True.intro⟩

theorem prime_59 : Nat.Prime 59 := by
  decide +kernel

theorem prime_39821 : Nat.Prime 39821 := by
  apply prime_of_checked 39821 2 [2,2,5,11,181] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 39821)^((39821-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 39821)^((39821-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 39821)^((39821-1)/11)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 39821)^((39821-1)/181)≠1 := power_ne_one [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_181,h181,True.intro⟩

theorem prime_2999998659101 : Nat.Prime 2999998659101 := by
  apply prime_of_checked 2999998659101 2 [2,2,5,5,59,113,113,39821] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999998659101)^((2999998659101-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999998659101)^((2999998659101-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999998659101)^((2999998659101-1)/59)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 2999998659101)^((2999998659101-1)/113)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h39821 : (2 : ZMod 2999998659101)^((2999998659101-1)/39821)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_59,h59,prime_113,h113,prime_113,h113,prime_39821,h39821,True.intro⟩

theorem prime_61 : Nat.Prime 61 := by
  decide +kernel

theorem prime_163 : Nat.Prime 163 := by
  decide +kernel

theorem prime_384029 : Nat.Prime 384029 := by
  apply prime_of_checked 384029 2 [2,2,19,31,163] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 384029)^((384029-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 384029)^((384029-1)/19)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 384029)^((384029-1)/31)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 384029)^((384029-1)/163)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_31,h31,prime_163,h163,True.intro⟩

theorem prime_3072233 : Nat.Prime 3072233 := by
  apply prime_of_checked 3072233 3 [2,2,2,384029] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3072233)^((3072233-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h384029 : (3 : ZMod 3072233)^((3072233-1)/384029)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_384029,h384029,True.intro⟩

theorem prime_12295076467 : Nat.Prime 12295076467 := by
  apply prime_of_checked 12295076467 11 [2,3,23,29,3072233] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 12295076467)^((12295076467-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 12295076467)^((12295076467-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 12295076467)^((12295076467-1)/23)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 12295076467)^((12295076467-1)/29)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3072233 : (11 : ZMod 12295076467)^((12295076467-1)/3072233)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_29,h29,prime_3072233,h3072233,True.intro⟩

end A154258.FourthWindowPrimes
