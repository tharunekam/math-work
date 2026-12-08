import KernelPratt
import FourthPratt001
import FourthPratt030
import FourthPratt003
import FourthPratt020
import FourthPratt005
import FourthPratt004
import FourthPratt007
import FourthPratt002
import FourthPratt006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_29611 : Nat.Prime 29611 := by
  apply prime_of_checked 29611 3 [2,3,3,5,7,47] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 29611)^((29611-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 29611)^((29611-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 29611)^((29611-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 29611)^((29611-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 29611)^((29611-1)/47)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_47,h47,True.intro⟩

theorem prime_3000002635691 : Nat.Prime 3000002635691 := by
  apply prime_of_checked 3000002635691 6 [2,5,1571,6449,29611] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000002635691)^((3000002635691-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3000002635691)^((3000002635691-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1571 : (6 : ZMod 3000002635691)^((3000002635691-1)/1571)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6449 : (6 : ZMod 3000002635691)^((3000002635691-1)/6449)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29611 : (6 : ZMod 3000002635691)^((3000002635691-1)/29611)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_1571,h1571,prime_6449,h6449,prime_29611,h29611,True.intro⟩

theorem prime_5573 : Nat.Prime 5573 := by
  decide +kernel

theorem prime_3000002633141 : Nat.Prime 3000002633141 := by
  apply prime_of_checked 3000002633141 2 [2,2,5,29,149,5573,6229] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002633141)^((3000002633141-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000002633141)^((3000002633141-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 3000002633141)^((3000002633141-1)/29)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 3000002633141)^((3000002633141-1)/149)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5573 : (2 : ZMod 3000002633141)^((3000002633141-1)/5573)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6229 : (2 : ZMod 3000002633141)^((3000002633141-1)/6229)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_29,h29,prime_149,h149,prime_5573,h5573,prime_6229,h6229,True.intro⟩

theorem prime_359 : Nat.Prime 359 := by
  decide +kernel

theorem prime_921913 : Nat.Prime 921913 := by
  apply prime_of_checked 921913 5 [2,2,2,3,107,359] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 921913)^((921913-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 921913)^((921913-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 921913)^((921913-1)/107)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (5 : ZMod 921913)^((921913-1)/359)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_107,h107,prime_359,h359,True.intro⟩

theorem prime_3000002624779 : Nat.Prime 3000002624779 := by
  apply prime_of_checked 3000002624779 2 [2,3,17,61,523,921913] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002624779)^((3000002624779-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002624779)^((3000002624779-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3000002624779)^((3000002624779-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 3000002624779)^((3000002624779-1)/61)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h523 : (2 : ZMod 3000002624779)^((3000002624779-1)/523)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h921913 : (2 : ZMod 3000002624779)^((3000002624779-1)/921913)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_61,h61,prime_523,h523,prime_921913,h921913,True.intro⟩

theorem prime_1276271 : Nat.Prime 1276271 := by
  apply prime_of_checked 1276271 31 [2,5,23,31,179] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (31 : ZMod 1276271)^((1276271-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (31 : ZMod 1276271)^((1276271-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (31 : ZMod 1276271)^((1276271-1)/23)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (31 : ZMod 1276271)^((1276271-1)/31)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (31 : ZMod 1276271)^((1276271-1)/179)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_23,h23,prime_31,h31,prime_179,h179,True.intro⟩

theorem prime_293542331 : Nat.Prime 293542331 := by
  apply prime_of_checked 293542331 2 [2,5,23,1276271] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 293542331)^((293542331-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 293542331)^((293542331-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 293542331)^((293542331-1)/23)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1276271 : (2 : ZMod 293542331)^((293542331-1)/1276271)≠1 := power_ne_one [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_23,h23,prime_1276271,h1276271,True.intro⟩

theorem prime_3000002622821 : Nat.Prime 3000002622821 := by
  apply prime_of_checked 3000002622821 3 [2,2,5,7,73,293542331] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002622821)^((3000002622821-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000002622821)^((3000002622821-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3000002622821)^((3000002622821-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 3000002622821)^((3000002622821-1)/73)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293542331 : (3 : ZMod 3000002622821)^((3000002622821-1)/293542331)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_73,h73,prime_293542331,h293542331,True.intro⟩

theorem prime_31699 : Nat.Prime 31699 := by
  apply prime_of_checked 31699 2 [2,3,3,3,587] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 31699)^((31699-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 31699)^((31699-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (2 : ZMod 31699)^((31699-1)/587)≠1 := power_ne_one [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_587,h587,True.intro⟩

theorem prime_515996323 : Nat.Prime 515996323 := by
  apply prime_of_checked 515996323 3 [2,3,2713,31699] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 515996323)^((515996323-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 515996323)^((515996323-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2713 : (3 : ZMod 515996323)^((515996323-1)/2713)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31699 : (3 : ZMod 515996323)^((515996323-1)/31699)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2713,h2713,prime_31699,h31699,True.intro⟩

theorem prime_3000002621923 : Nat.Prime 3000002621923 := by
  apply prime_of_checked 3000002621923 2 [2,3,3,17,19,515996323] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002621923)^((3000002621923-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002621923)^((3000002621923-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3000002621923)^((3000002621923-1)/17)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 3000002621923)^((3000002621923-1)/19)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h515996323 : (2 : ZMod 3000002621923)^((3000002621923-1)/515996323)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_19,h19,prime_515996323,h515996323,True.intro⟩

theorem prime_1663 : Nat.Prime 1663 := by
  decide +kernel

theorem prime_7619867 : Nat.Prime 7619867 := by
  apply prime_of_checked 7619867 2 [2,29,79,1663] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7619867)^((7619867-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 7619867)^((7619867-1)/29)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 7619867)^((7619867-1)/79)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1663 : (2 : ZMod 7619867)^((7619867-1)/1663)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_79,h79,prime_1663,h1663,True.intro⟩

theorem prime_3000002596837 : Nat.Prime 3000002596837 := by
  apply prime_of_checked 3000002596837 2 [2,2,3,7,43,109,7619867] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002596837)^((3000002596837-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002596837)^((3000002596837-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000002596837)^((3000002596837-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 3000002596837)^((3000002596837-1)/43)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 3000002596837)^((3000002596837-1)/109)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7619867 : (2 : ZMod 3000002596837)^((3000002596837-1)/7619867)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_43,h43,prime_109,h109,prime_7619867,h7619867,True.intro⟩

theorem prime_12161 : Nat.Prime 12161 := by
  apply prime_of_checked 12161 3 [2,2,2,2,2,2,2,5,19] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 12161)^((12161-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 12161)^((12161-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 12161)^((12161-1)/19)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_19,h19,True.intro⟩

theorem prime_1747 : Nat.Prime 1747 := by
  decide +kernel

theorem prime_3245927 : Nat.Prime 3245927 := by
  apply prime_of_checked 3245927 5 [2,929,1747] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3245927)^((3245927-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h929 : (5 : ZMod 3245927)^((3245927-1)/929)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1747 : (5 : ZMod 3245927)^((3245927-1)/1747)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_929,h929,prime_1747,h1747,True.intro⟩

theorem prime_3000002586773 : Nat.Prime 3000002586773 := by
  apply prime_of_checked 3000002586773 5 [2,2,19,12161,3245927] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002586773)^((3000002586773-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 3000002586773)^((3000002586773-1)/19)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12161 : (5 : ZMod 3000002586773)^((3000002586773-1)/12161)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3245927 : (5 : ZMod 3000002586773)^((3000002586773-1)/3245927)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_12161,h12161,prime_3245927,h3245927,True.intro⟩

theorem prime_1277 : Nat.Prime 1277 := by
  decide +kernel

theorem prime_709 : Nat.Prime 709 := by
  decide +kernel

theorem prime_45377 : Nat.Prime 45377 := by
  apply prime_of_checked 45377 3 [2,2,2,2,2,2,709] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 45377)^((45377-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h709 : (3 : ZMod 45377)^((45377-1)/709)≠1 := power_ne_one [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_709,h709,True.intro⟩

theorem prime_3000002522189 : Nat.Prime 3000002522189 := by
  apply prime_of_checked 3000002522189 2 [2,2,7,43,43,1277,45377] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002522189)^((3000002522189-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000002522189)^((3000002522189-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 3000002522189)^((3000002522189-1)/43)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1277 : (2 : ZMod 3000002522189)^((3000002522189-1)/1277)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45377 : (2 : ZMod 3000002522189)^((3000002522189-1)/45377)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_43,h43,prime_43,h43,prime_1277,h1277,prime_45377,h45377,True.intro⟩

theorem prime_3037 : Nat.Prime 3037 := by
  decide +kernel

theorem prime_48593 : Nat.Prime 48593 := by
  apply prime_of_checked 48593 3 [2,2,2,2,3037] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 48593)^((48593-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3037 : (3 : ZMod 48593)^((48593-1)/3037)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3037,h3037,True.intro⟩

theorem prime_37999727 : Nat.Prime 37999727 := by
  apply prime_of_checked 37999727 5 [2,17,23,48593] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 37999727)^((37999727-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 37999727)^((37999727-1)/17)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 37999727)^((37999727-1)/23)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h48593 : (5 : ZMod 37999727)^((37999727-1)/48593)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_23,h23,prime_48593,h48593,True.intro⟩

theorem prime_500000407867 : Nat.Prime 500000407867 := by
  apply prime_of_checked 500000407867 2 [2,3,3,17,43,37999727] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 500000407867)^((500000407867-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 500000407867)^((500000407867-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 500000407867)^((500000407867-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 500000407867)^((500000407867-1)/43)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37999727 : (2 : ZMod 500000407867)^((500000407867-1)/37999727)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_43,h43,prime_37999727,h37999727,True.intro⟩

theorem prime_3000002447203 : Nat.Prime 3000002447203 := by
  apply prime_of_checked 3000002447203 3 [2,3,500000407867] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002447203)^((3000002447203-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002447203)^((3000002447203-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000407867 : (3 : ZMod 3000002447203)^((3000002447203-1)/500000407867)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000407867,h500000407867,True.intro⟩

theorem prime_11681 : Nat.Prime 11681 := by
  apply prime_of_checked 11681 3 [2,2,2,2,2,5,73] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 11681)^((11681-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 11681)^((11681-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 11681)^((11681-1)/73)≠1 := power_ne_one [false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_73,h73,True.intro⟩

theorem prime_443879 : Nat.Prime 443879 := by
  apply prime_of_checked 443879 7 [2,19,11681] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 443879)^((443879-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 443879)^((443879-1)/19)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11681 : (7 : ZMod 443879)^((443879-1)/11681)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_11681,h11681,True.intro⟩

theorem prime_50602207 : Nat.Prime 50602207 := by
  apply prime_of_checked 50602207 5 [2,3,19,443879] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 50602207)^((50602207-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 50602207)^((50602207-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 50602207)^((50602207-1)/19)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h443879 : (5 : ZMod 50602207)^((50602207-1)/443879)≠1 := power_ne_one [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_443879,h443879,True.intro⟩

theorem prime_3000002444203 : Nat.Prime 3000002444203 := by
  apply prime_of_checked 3000002444203 2 [2,3,41,241,50602207] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002444203)^((3000002444203-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000002444203)^((3000002444203-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 3000002444203)^((3000002444203-1)/41)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 3000002444203)^((3000002444203-1)/241)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h50602207 : (2 : ZMod 3000002444203)^((3000002444203-1)/50602207)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_41,h41,prime_241,h241,prime_50602207,h50602207,True.intro⟩

theorem prime_5519 : Nat.Prime 5519 := by
  decide +kernel

end A154258.FourthWindowPrimes
