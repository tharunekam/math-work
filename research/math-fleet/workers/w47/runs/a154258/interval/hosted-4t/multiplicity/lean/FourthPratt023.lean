import KernelPratt
import FourthPratt001
import FourthPratt022
import FourthPratt005
import FourthPratt002
import FourthPratt009
import FourthPratt008
import FourthPratt016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_443731 : Nat.Prime 443731 := by
  apply prime_of_checked 443731 2 [2,3,5,7,2113] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 443731)^((443731-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 443731)^((443731-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 443731)^((443731-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 443731)^((443731-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2113 : (2 : ZMod 443731)^((443731-1)/2113)≠1 := power_ne_one [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_2113,h2113,True.intro⟩

theorem prime_187489659431 : Nat.Prime 187489659431 := by
  apply prime_of_checked 187489659431 14 [2,5,29,31,47,443731] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 187489659431)^((187489659431-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 187489659431)^((187489659431-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (14 : ZMod 187489659431)^((187489659431-1)/29)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (14 : ZMod 187489659431)^((187489659431-1)/31)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (14 : ZMod 187489659431)^((187489659431-1)/47)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h443731 : (14 : ZMod 187489659431)^((187489659431-1)/443731)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_29,h29,prime_31,h31,prime_47,h47,prime_443731,h443731,True.intro⟩

theorem prime_1499917275449 : Nat.Prime 1499917275449 := by
  apply prime_of_checked 1499917275449 3 [2,2,2,187489659431] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1499917275449)^((1499917275449-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h187489659431 : (3 : ZMod 1499917275449)^((1499917275449-1)/187489659431)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_187489659431,h187489659431,True.intro⟩

theorem prime_2999834550899 : Nat.Prime 2999834550899 := by
  apply prime_of_checked 2999834550899 2 [2,1499917275449] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999834550899)^((2999834550899-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499917275449 : (2 : ZMod 2999834550899)^((2999834550899-1)/1499917275449)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499917275449,h1499917275449,True.intro⟩

theorem prime_40751 : Nat.Prime 40751 := by
  apply prime_of_checked 40751 14 [2,5,5,5,163] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 40751)^((40751-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 40751)^((40751-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (14 : ZMod 40751)^((40751-1)/163)≠1 := power_ne_one [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_163,h163,True.intro⟩

theorem prime_1019 : Nat.Prime 1019 := by
  decide +kernel

theorem prime_61141 : Nat.Prime 61141 := by
  apply prime_of_checked 61141 6 [2,2,3,5,1019] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 61141)^((61141-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 61141)^((61141-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 61141)^((61141-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1019 : (6 : ZMod 61141)^((61141-1)/1019)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_1019,h1019,True.intro⟩

theorem prime_214273892627 : Nat.Prime 214273892627 := by
  apply prime_of_checked 214273892627 2 [2,43,40751,61141] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 214273892627)^((214273892627-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 214273892627)^((214273892627-1)/43)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40751 : (2 : ZMod 214273892627)^((214273892627-1)/40751)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61141 : (2 : ZMod 214273892627)^((214273892627-1)/61141)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_40751,h40751,prime_61141,h61141,True.intro⟩

theorem prime_2999834496779 : Nat.Prime 2999834496779 := by
  apply prime_of_checked 2999834496779 2 [2,7,214273892627] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999834496779)^((2999834496779-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999834496779)^((2999834496779-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h214273892627 : (2 : ZMod 2999834496779)^((2999834496779-1)/214273892627)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_214273892627,h214273892627,True.intro⟩

theorem prime_3271 : Nat.Prime 3271 := by
  decide +kernel

theorem prime_14741 : Nat.Prime 14741 := by
  apply prime_of_checked 14741 2 [2,2,5,11,67] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 14741)^((14741-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 14741)^((14741-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 14741)^((14741-1)/11)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 14741)^((14741-1)/67)≠1 := power_ne_one [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_67,h67,True.intro⟩

theorem prime_29483 : Nat.Prime 29483 := by
  apply prime_of_checked 29483 2 [2,14741] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 29483)^((29483-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14741 : (2 : ZMod 29483)^((29483-1)/14741)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_14741,h14741,True.intro⟩

theorem prime_58967 : Nat.Prime 58967 := by
  apply prime_of_checked 58967 5 [2,29483] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 58967)^((58967-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29483 : (5 : ZMod 58967)^((58967-1)/29483)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29483,h29483,True.intro⟩

theorem prime_12736873 : Nat.Prime 12736873 := by
  apply prime_of_checked 12736873 11 [2,2,2,3,3,3,58967] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 12736873)^((12736873-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 12736873)^((12736873-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h58967 : (11 : ZMod 12736873)^((12736873-1)/58967)≠1 := power_ne_one [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_58967,h58967,True.intro⟩

theorem prime_2999686433977 : Nat.Prime 2999686433977 := by
  apply prime_of_checked 2999686433977 5 [2,2,2,3,3,3271,12736873] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999686433977)^((2999686433977-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999686433977)^((2999686433977-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3271 : (5 : ZMod 2999686433977)^((2999686433977-1)/3271)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12736873 : (5 : ZMod 2999686433977)^((2999686433977-1)/12736873)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3271,h3271,prime_12736873,h12736873,True.intro⟩

theorem prime_419 : Nat.Prime 419 := by
  decide +kernel

theorem prime_593 : Nat.Prime 593 := by
  decide +kernel

theorem prime_1289 : Nat.Prime 1289 := by
  decide +kernel

theorem prime_2999685937459 : Nat.Prime 2999685937459 := by
  apply prime_of_checked 2999685937459 2 [2,3,7,223,419,593,1289] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999685937459)^((2999685937459-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999685937459)^((2999685937459-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999685937459)^((2999685937459-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 2999685937459)^((2999685937459-1)/223)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (2 : ZMod 2999685937459)^((2999685937459-1)/419)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h593 : (2 : ZMod 2999685937459)^((2999685937459-1)/593)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1289 : (2 : ZMod 2999685937459)^((2999685937459-1)/1289)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_223,h223,prime_419,h419,prime_593,h593,prime_1289,h1289,True.intro⟩

theorem prime_13297 : Nat.Prime 13297 := by
  apply prime_of_checked 13297 5 [2,2,2,2,3,277] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 13297)^((13297-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13297)^((13297-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (5 : ZMod 13297)^((13297-1)/277)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_277,h277,True.intro⟩

theorem prime_373 : Nat.Prime 373 := by
  decide +kernel

theorem prime_1790401 : Nat.Prime 1790401 := by
  apply prime_of_checked 1790401 19 [2,2,2,2,2,2,3,5,5,373] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 1790401)^((1790401-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 1790401)^((1790401-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 1790401)^((1790401-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h373 : (19 : ZMod 1790401)^((1790401-1)/373)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_373,h373,True.intro⟩

theorem prime_2999677224223 : Nat.Prime 2999677224223 := by
  apply prime_of_checked 2999677224223 3 [2,3,3,7,13297,1790401] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999677224223)^((2999677224223-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999677224223)^((2999677224223-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2999677224223)^((2999677224223-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13297 : (3 : ZMod 2999677224223)^((2999677224223-1)/13297)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1790401 : (3 : ZMod 2999677224223)^((2999677224223-1)/1790401)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_13297,h13297,prime_1790401,h1790401,True.intro⟩

theorem prime_1033 : Nat.Prime 1033 := by
  decide +kernel

theorem prime_8933 : Nat.Prime 8933 := by
  decide +kernel

theorem prime_1693 : Nat.Prime 1693 := by
  decide +kernel

theorem prime_162529 : Nat.Prime 162529 := by
  apply prime_of_checked 162529 7 [2,2,2,2,2,3,1693] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 162529)^((162529-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 162529)^((162529-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1693 : (7 : ZMod 162529)^((162529-1)/1693)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1693,h1693,True.intro⟩

theorem prime_2999566636763 : Nat.Prime 2999566636763 := by
  apply prime_of_checked 2999566636763 2 [2,1033,8933,162529] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999566636763)^((2999566636763-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1033 : (2 : ZMod 2999566636763)^((2999566636763-1)/1033)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8933 : (2 : ZMod 2999566636763)^((2999566636763-1)/8933)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h162529 : (2 : ZMod 2999566636763)^((2999566636763-1)/162529)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1033,h1033,prime_8933,h8933,prime_162529,h162529,True.intro⟩

theorem prime_109141 : Nat.Prime 109141 := by
  apply prime_of_checked 109141 2 [2,2,3,5,17,107] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 109141)^((109141-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 109141)^((109141-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 109141)^((109141-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 109141)^((109141-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 109141)^((109141-1)/107)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_107,h107,True.intro⟩

theorem prime_737356597 : Nat.Prime 737356597 := by
  apply prime_of_checked 737356597 2 [2,2,3,563,109141] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 737356597)^((737356597-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 737356597)^((737356597-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h563 : (2 : ZMod 737356597)^((737356597-1)/563)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109141 : (2 : ZMod 737356597)^((737356597-1)/109141)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_563,h563,prime_109141,h109141,True.intro⟩

theorem prime_499927772767 : Nat.Prime 499927772767 := by
  apply prime_of_checked 499927772767 5 [2,3,113,737356597] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 499927772767)^((499927772767-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 499927772767)^((499927772767-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 499927772767)^((499927772767-1)/113)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h737356597 : (5 : ZMod 499927772767)^((499927772767-1)/737356597)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_113,h113,prime_737356597,h737356597,True.intro⟩

theorem prime_2999566636603 : Nat.Prime 2999566636603 := by
  apply prime_of_checked 2999566636603 2 [2,3,499927772767] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999566636603)^((2999566636603-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999566636603)^((2999566636603-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499927772767 : (2 : ZMod 2999566636603)^((2999566636603-1)/499927772767)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_499927772767,h499927772767,True.intro⟩

theorem prime_1187 : Nat.Prime 1187 := by
  decide +kernel

theorem prime_16619 : Nat.Prime 16619 := by
  apply prime_of_checked 16619 2 [2,7,1187] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16619)^((16619-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 16619)^((16619-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1187 : (2 : ZMod 16619)^((16619-1)/1187)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_1187,h1187,True.intro⟩

theorem prime_1185599461 : Nat.Prime 1185599461 := by
  apply prime_of_checked 1185599461 11 [2,2,3,5,29,41,16619] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1185599461)^((1185599461-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1185599461)^((1185599461-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1185599461)^((1185599461-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 1185599461)^((1185599461-1)/29)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (11 : ZMod 1185599461)^((1185599461-1)/41)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16619 : (11 : ZMod 1185599461)^((1185599461-1)/16619)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_29,h29,prime_41,h41,prime_16619,h16619,True.intro⟩

theorem prime_2999566636331 : Nat.Prime 2999566636331 := by
  apply prime_of_checked 2999566636331 2 [2,5,11,23,1185599461] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999566636331)^((2999566636331-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999566636331)^((2999566636331-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2999566636331)^((2999566636331-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999566636331)^((2999566636331-1)/23)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1185599461 : (2 : ZMod 2999566636331)^((2999566636331-1)/1185599461)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_23,h23,prime_1185599461,h1185599461,True.intro⟩

theorem prime_4007 : Nat.Prime 4007 := by
  decide +kernel

theorem prime_296519 : Nat.Prime 296519 := by
  apply prime_of_checked 296519 11 [2,37,4007] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 296519)^((296519-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (11 : ZMod 296519)^((296519-1)/37)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4007 : (11 : ZMod 296519)^((296519-1)/4007)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_4007,h4007,True.intro⟩

theorem prime_233 : Nat.Prime 233 := by
  decide +kernel

theorem prime_1685989 : Nat.Prime 1685989 := by
  apply prime_of_checked 1685989 2 [2,2,3,3,3,67,233] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1685989)^((1685989-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1685989)^((1685989-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 1685989)^((1685989-1)/67)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 1685989)^((1685989-1)/233)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_67,h67,prime_233,h233,True.intro⟩

end A154258.FourthWindowPrimes
