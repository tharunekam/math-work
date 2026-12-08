import KernelPratt
import FourthPratt001
import FourthPratt018
import FourthPratt003
import FourthPratt002
import FourthPratt013
import FourthPratt004
import FourthPratt017
import FourthPratt009
import FourthPratt005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_3000000127027 : Nat.Prime 3000000127027 := by
  apply prime_of_checked 3000000127027 2 [2,3,7,31,1409,1635307] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000127027)^((3000000127027-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000127027)^((3000000127027-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000000127027)^((3000000127027-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 3000000127027)^((3000000127027-1)/31)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1409 : (2 : ZMod 3000000127027)^((3000000127027-1)/1409)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1635307 : (2 : ZMod 3000000127027)^((3000000127027-1)/1635307)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_31,h31,prime_1409,h1409,prime_1635307,h1635307,True.intro⟩

theorem prime_8863 : Nat.Prime 8863 := by
  decide +kernel

theorem prime_15439 : Nat.Prime 15439 := by
  apply prime_of_checked 15439 3 [2,3,31,83] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 15439)^((15439-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 15439)^((15439-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 15439)^((15439-1)/31)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 15439)^((15439-1)/83)≠1 := power_ne_one [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_83,h83,True.intro⟩

theorem prime_277903 : Nat.Prime 277903 := by
  apply prime_of_checked 277903 6 [2,3,3,15439] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 277903)^((277903-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 277903)^((277903-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15439 : (6 : ZMod 277903)^((277903-1)/15439)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_15439,h15439,True.intro⟩

theorem prime_3000000124003 : Nat.Prime 3000000124003 := by
  apply prime_of_checked 3000000124003 2 [2,3,7,29,8863,277903] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000124003)^((3000000124003-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000124003)^((3000000124003-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000000124003)^((3000000124003-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 3000000124003)^((3000000124003-1)/29)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8863 : (2 : ZMod 3000000124003)^((3000000124003-1)/8863)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h277903 : (2 : ZMod 3000000124003)^((3000000124003-1)/277903)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_29,h29,prime_8863,h8863,prime_277903,h277903,True.intro⟩

theorem prime_7559 : Nat.Prime 7559 := by
  decide +kernel

theorem prime_3000000121691 : Nat.Prime 3000000121691 := by
  apply prime_of_checked 3000000121691 2 [2,5,11,13,13,37,577,7559] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000121691)^((3000000121691-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000000121691)^((3000000121691-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3000000121691)^((3000000121691-1)/11)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 3000000121691)^((3000000121691-1)/13)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 3000000121691)^((3000000121691-1)/37)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h577 : (2 : ZMod 3000000121691)^((3000000121691-1)/577)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7559 : (2 : ZMod 3000000121691)^((3000000121691-1)/7559)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_13,h13,prime_13,h13,prime_37,h37,prime_577,h577,prime_7559,h7559,True.intro⟩

theorem prime_19699 : Nat.Prime 19699 := by
  apply prime_of_checked 19699 7 [2,3,7,7,67] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 19699)^((19699-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 19699)^((19699-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 19699)^((19699-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 19699)^((19699-1)/67)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_67,h67,True.intro⟩

theorem prime_270270281 : Nat.Prime 270270281 := by
  apply prime_of_checked 270270281 3 [2,2,2,5,7,7,7,19699] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 270270281)^((270270281-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 270270281)^((270270281-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 270270281)^((270270281-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19699 : (3 : ZMod 270270281)^((270270281-1)/19699)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_7,h7,prime_7,h7,prime_19699,h19699,True.intro⟩

theorem prime_500000019851 : Nat.Prime 500000019851 := by
  apply prime_of_checked 500000019851 2 [2,5,5,37,270270281] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 500000019851)^((500000019851-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 500000019851)^((500000019851-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 500000019851)^((500000019851-1)/37)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h270270281 : (2 : ZMod 500000019851)^((500000019851-1)/270270281)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_37,h37,prime_270270281,h270270281,True.intro⟩

theorem prime_3000000119107 : Nat.Prime 3000000119107 := by
  apply prime_of_checked 3000000119107 2 [2,3,500000019851] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000119107)^((3000000119107-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000119107)^((3000000119107-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000019851 : (2 : ZMod 3000000119107)^((3000000119107-1)/500000019851)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000019851,h500000019851,True.intro⟩

theorem prime_249971 : Nat.Prime 249971 := by
  apply prime_of_checked 249971 6 [2,5,7,3571] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 249971)^((249971-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 249971)^((249971-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 249971)^((249971-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3571 : (6 : ZMod 249971)^((249971-1)/3571)≠1 := power_ne_one [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_3571,h3571,True.intro⟩

theorem prime_19497739 : Nat.Prime 19497739 := by
  apply prime_of_checked 19497739 2 [2,3,13,249971] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 19497739)^((19497739-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 19497739)^((19497739-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 19497739)^((19497739-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h249971 : (2 : ZMod 19497739)^((19497739-1)/249971)≠1 := power_ne_one [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_249971,h249971,True.intro⟩

theorem prime_3000000113497 : Nat.Prime 3000000113497 := by
  apply prime_of_checked 3000000113497 10 [2,2,2,3,3,2137,19497739] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 3000000113497)^((3000000113497-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 3000000113497)^((3000000113497-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2137 : (10 : ZMod 3000000113497)^((3000000113497-1)/2137)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19497739 : (10 : ZMod 3000000113497)^((3000000113497-1)/19497739)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_2137,h2137,prime_19497739,h19497739,True.intro⟩

theorem prime_1707977 : Nat.Prime 1707977 := by
  apply prime_of_checked 1707977 3 [2,2,2,31,71,97] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1707977)^((1707977-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1707977)^((1707977-1)/31)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 1707977)^((1707977-1)/71)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 1707977)^((1707977-1)/97)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_31,h31,prime_71,h71,prime_97,h97,True.intro⟩

theorem prime_3000000113329 : Nat.Prime 3000000113329 := by
  apply prime_of_checked 3000000113329 13 [2,2,2,2,3,23,37,43,1707977] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3000000113329)^((3000000113329-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3000000113329)^((3000000113329-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 3000000113329)^((3000000113329-1)/23)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (13 : ZMod 3000000113329)^((3000000113329-1)/37)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (13 : ZMod 3000000113329)^((3000000113329-1)/43)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1707977 : (13 : ZMod 3000000113329)^((3000000113329-1)/1707977)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_23,h23,prime_37,h37,prime_43,h43,prime_1707977,h1707977,True.intro⟩

theorem prime_7393 : Nat.Prime 7393 := by
  decide +kernel

theorem prime_29573 : Nat.Prime 29573 := by
  apply prime_of_checked 29573 2 [2,2,7393] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 29573)^((29573-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7393 : (2 : ZMod 29573)^((29573-1)/7393)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7393,h7393,True.intro⟩

theorem prime_1110288713 : Nat.Prime 1110288713 := by
  apply prime_of_checked 1110288713 3 [2,2,2,13,19,19,29573] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1110288713)^((1110288713-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1110288713)^((1110288713-1)/13)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1110288713)^((1110288713-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29573 : (3 : ZMod 1110288713)^((1110288713-1)/29573)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_19,h19,prime_19,h19,prime_29573,h29573,True.intro⟩

theorem prime_3000000102527 : Nat.Prime 3000000102527 := by
  apply prime_of_checked 3000000102527 5 [2,7,193,1110288713] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000102527)^((3000000102527-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3000000102527)^((3000000102527-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (5 : ZMod 3000000102527)^((3000000102527-1)/193)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1110288713 : (5 : ZMod 3000000102527)^((3000000102527-1)/1110288713)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_193,h193,prime_1110288713,h1110288713,True.intro⟩

theorem prime_20970223 : Nat.Prime 20970223 := by
  apply prime_of_checked 20970223 3 [2,3,7,13,193,199] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 20970223)^((20970223-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 20970223)^((20970223-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 20970223)^((20970223-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 20970223)^((20970223-1)/13)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (3 : ZMod 20970223)^((20970223-1)/193)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 20970223)^((20970223-1)/199)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_193,h193,prime_199,h199,True.intro⟩

theorem prime_1500000051191 : Nat.Prime 1500000051191 := by
  apply prime_of_checked 1500000051191 11 [2,5,23,311,20970223] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1500000051191)^((1500000051191-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1500000051191)^((1500000051191-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 1500000051191)^((1500000051191-1)/23)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h311 : (11 : ZMod 1500000051191)^((1500000051191-1)/311)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20970223 : (11 : ZMod 1500000051191)^((1500000051191-1)/20970223)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_23,h23,prime_311,h311,prime_20970223,h20970223,True.intro⟩

theorem prime_3000000102383 : Nat.Prime 3000000102383 := by
  apply prime_of_checked 3000000102383 5 [2,1500000051191] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000102383)^((3000000102383-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1500000051191 : (5 : ZMod 3000000102383)^((3000000102383-1)/1500000051191)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1500000051191,h1500000051191,True.intro⟩

theorem prime_2659 : Nat.Prime 2659 := by
  decide +kernel

theorem prime_26591 : Nat.Prime 26591 := by
  apply prime_of_checked 26591 22 [2,5,2659] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (22 : ZMod 26591)^((26591-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 26591)^((26591-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2659 : (22 : ZMod 26591)^((26591-1)/2659)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_2659,h2659,True.intro⟩

theorem prime_1253557 : Nat.Prime 1253557 := by
  apply prime_of_checked 1253557 2 [2,2,3,3,3,3,53,73] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1253557)^((1253557-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1253557)^((1253557-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 1253557)^((1253557-1)/53)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 1253557)^((1253557-1)/73)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_53,h53,prime_73,h73,True.intro⟩

theorem prime_3000000076831 : Nat.Prime 3000000076831 := by
  apply prime_of_checked 3000000076831 3 [2,3,3,5,26591,1253557] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000076831)^((3000000076831-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000000076831)^((3000000076831-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000000076831)^((3000000076831-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26591 : (3 : ZMod 3000000076831)^((3000000076831-1)/26591)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1253557 : (3 : ZMod 3000000076831)^((3000000076831-1)/1253557)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_26591,h26591,prime_1253557,h1253557,True.intro⟩

theorem prime_345067 : Nat.Prime 345067 := by
  apply prime_of_checked 345067 2 [2,3,17,17,199] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 345067)^((345067-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 345067)^((345067-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 345067)^((345067-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 345067)^((345067-1)/199)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_17,h17,prime_199,h199,True.intro⟩

theorem prime_2732240507 : Nat.Prime 2732240507 := by
  apply prime_of_checked 2732240507 2 [2,37,107,345067] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2732240507)^((2732240507-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2732240507)^((2732240507-1)/37)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 2732240507)^((2732240507-1)/107)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h345067 : (2 : ZMod 2732240507)^((2732240507-1)/345067)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_107,h107,prime_345067,h345067,True.intro⟩

end A154258.FourthWindowPrimes
