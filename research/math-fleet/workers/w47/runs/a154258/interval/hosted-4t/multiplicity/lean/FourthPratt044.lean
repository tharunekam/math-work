import KernelPratt
import FourthPratt001
import FourthPratt015
import FourthPratt005
import FourthPratt043
import FourthPratt006
import FourthPratt039
import FourthPratt002
import FourthPratt003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2735572122653 : Nat.Prime 2735572122653 := by
  apply prime_of_checked 2735572122653 2 [2,2,1429,6323,75689] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735572122653)^((2735572122653-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (2 : ZMod 2735572122653)^((2735572122653-1)/1429)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6323 : (2 : ZMod 2735572122653)^((2735572122653-1)/6323)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h75689 : (2 : ZMod 2735572122653)^((2735572122653-1)/75689)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_1429,h1429,prime_6323,h6323,prime_75689,h75689,True.intro⟩

theorem prime_255409876331 : Nat.Prime 255409876331 := by
  apply prime_of_checked 255409876331 2 [2,5,7,19,107,811,2213] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 255409876331)^((255409876331-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 255409876331)^((255409876331-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 255409876331)^((255409876331-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 255409876331)^((255409876331-1)/19)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 255409876331)^((255409876331-1)/107)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h811 : (2 : ZMod 255409876331)^((255409876331-1)/811)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2213 : (2 : ZMod 255409876331)^((255409876331-1)/2213)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_19,h19,prime_107,h107,prime_811,h811,prime_2213,h2213,True.intro⟩

theorem prime_2043279010649 : Nat.Prime 2043279010649 := by
  apply prime_of_checked 2043279010649 3 [2,2,2,255409876331] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2043279010649)^((2043279010649-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h255409876331 : (3 : ZMod 2043279010649)^((2043279010649-1)/255409876331)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_255409876331,h255409876331,True.intro⟩

theorem prime_599 : Nat.Prime 599 := by
  decide +kernel

theorem prime_118253 : Nat.Prime 118253 := by
  apply prime_of_checked 118253 3 [2,2,17,37,47] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 118253)^((118253-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 118253)^((118253-1)/17)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 118253)^((118253-1)/37)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 118253)^((118253-1)/47)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_17,h17,prime_37,h37,prime_47,h47,True.intro⟩

theorem prime_236507 : Nat.Prime 236507 := by
  apply prime_of_checked 236507 2 [2,118253] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 236507)^((236507-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h118253 : (2 : ZMod 236507)^((236507-1)/118253)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_118253,h118253,True.intro⟩

theorem prime_495270254729 : Nat.Prime 495270254729 := by
  apply prime_of_checked 495270254729 3 [2,2,2,19,23,599,236507] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 495270254729)^((495270254729-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 495270254729)^((495270254729-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 495270254729)^((495270254729-1)/23)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h599 : (3 : ZMod 495270254729)^((495270254729-1)/599)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h236507 : (3 : ZMod 495270254729)^((495270254729-1)/236507)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_23,h23,prime_599,h599,prime_236507,h236507,True.intro⟩

theorem prime_863 : Nat.Prime 863 := by
  decide +kernel

theorem prime_12401 : Nat.Prime 12401 := by
  apply prime_of_checked 12401 3 [2,2,2,2,5,5,31] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 12401)^((12401-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 12401)^((12401-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 12401)^((12401-1)/31)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_31,h31,True.intro⟩

theorem prime_3000002300161 : Nat.Prime 3000002300161 := by
  apply prime_of_checked 3000002300161 28 [2,2,2,2,2,2,2,2,3,5,73,863,12401] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (28 : ZMod 3000002300161)^((3000002300161-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (28 : ZMod 3000002300161)^((3000002300161-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (28 : ZMod 3000002300161)^((3000002300161-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (28 : ZMod 3000002300161)^((3000002300161-1)/73)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h863 : (28 : ZMod 3000002300161)^((3000002300161-1)/863)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12401 : (28 : ZMod 3000002300161)^((3000002300161-1)/12401)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_73,h73,prime_863,h863,prime_12401,h12401,True.intro⟩

theorem prime_46489 : Nat.Prime 46489 := by
  apply prime_of_checked 46489 29 [2,2,2,3,13,149] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (29 : ZMod 46489)^((46489-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (29 : ZMod 46489)^((46489-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (29 : ZMod 46489)^((46489-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (29 : ZMod 46489)^((46489-1)/149)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_149,h149,True.intro⟩

theorem prime_89627 : Nat.Prime 89627 := by
  apply prime_of_checked 89627 2 [2,41,1093] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 89627)^((89627-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 89627)^((89627-1)/41)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1093 : (2 : ZMod 89627)^((89627-1)/1093)≠1 := power_ne_one [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41,h41,prime_1093,h1093,True.intro⟩

theorem prime_16132861 : Nat.Prime 16132861 := by
  apply prime_of_checked 16132861 2 [2,2,3,3,5,89627] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16132861)^((16132861-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 16132861)^((16132861-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 16132861)^((16132861-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89627 : (2 : ZMod 16132861)^((16132861-1)/89627)≠1 := power_ne_one [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_89627,h89627,True.intro⟩

theorem prime_3000002300117 : Nat.Prime 3000002300117 := by
  apply prime_of_checked 3000002300117 2 [2,2,46489,16132861] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002300117)^((3000002300117-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h46489 : (2 : ZMod 3000002300117)^((3000002300117-1)/46489)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16132861 : (2 : ZMod 3000002300117)^((3000002300117-1)/16132861)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_46489,h46489,prime_16132861,h16132861,True.intro⟩

theorem prime_17291 : Nat.Prime 17291 := by
  apply prime_of_checked 17291 6 [2,5,7,13,19] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 17291)^((17291-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 17291)^((17291-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 17291)^((17291-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 17291)^((17291-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 17291)^((17291-1)/19)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_13,h13,prime_19,h19,True.intro⟩

theorem prime_1867429 : Nat.Prime 1867429 := by
  apply prime_of_checked 1867429 10 [2,2,3,3,3,17291] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 1867429)^((1867429-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1867429)^((1867429-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17291 : (10 : ZMod 1867429)^((1867429-1)/17291)≠1 := power_ne_one [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_17291,h17291,True.intro⟩

theorem prime_145659463 : Nat.Prime 145659463 := by
  apply prime_of_checked 145659463 3 [2,3,13,1867429] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 145659463)^((145659463-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 145659463)^((145659463-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 145659463)^((145659463-1)/13)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1867429 : (3 : ZMod 145659463)^((145659463-1)/1867429)≠1 := power_ne_one [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_1867429,h1867429,True.intro⟩

theorem prime_3000002299949 : Nat.Prime 3000002299949 := by
  apply prime_of_checked 3000002299949 2 [2,2,19,271,145659463] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002299949)^((3000002299949-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 3000002299949)^((3000002299949-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 3000002299949)^((3000002299949-1)/271)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h145659463 : (2 : ZMod 3000002299949)^((3000002299949-1)/145659463)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_271,h271,prime_145659463,h145659463,True.intro⟩

theorem prime_5783 : Nat.Prime 5783 := by
  decide +kernel

theorem prime_2131 : Nat.Prime 2131 := by
  decide +kernel

theorem prime_59669 : Nat.Prime 59669 := by
  apply prime_of_checked 59669 2 [2,2,7,2131] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 59669)^((59669-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 59669)^((59669-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2131 : (2 : ZMod 59669)^((59669-1)/2131)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_2131,h2131,True.intro⟩

theorem prime_3000002299939 : Nat.Prime 3000002299939 := by
  apply prime_of_checked 3000002299939 13 [2,3,3,3,7,23,5783,59669] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3000002299939)^((3000002299939-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3000002299939)^((3000002299939-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 3000002299939)^((3000002299939-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 3000002299939)^((3000002299939-1)/23)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5783 : (13 : ZMod 3000002299939)^((3000002299939-1)/5783)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59669 : (13 : ZMod 3000002299939)^((3000002299939-1)/59669)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_23,h23,prime_5783,h5783,prime_59669,h59669,True.intro⟩

theorem prime_74101 : Nat.Prime 74101 := by
  apply prime_of_checked 74101 2 [2,2,3,5,5,13,19] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 74101)^((74101-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 74101)^((74101-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 74101)^((74101-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 74101)^((74101-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 74101)^((74101-1)/19)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_13,h13,prime_19,h19,True.intro⟩

theorem prime_741011 : Nat.Prime 741011 := by
  apply prime_of_checked 741011 2 [2,5,74101] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 741011)^((741011-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 741011)^((741011-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h74101 : (2 : ZMod 741011)^((741011-1)/74101)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_74101,h74101,True.intro⟩

theorem prime_9371 : Nat.Prime 9371 := by
  decide +kernel

theorem prime_18743 : Nat.Prime 18743 := by
  apply prime_of_checked 18743 5 [2,9371] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 18743)^((18743-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9371 : (5 : ZMod 18743)^((18743-1)/9371)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_9371,h9371,True.intro⟩

theorem prime_112459 : Nat.Prime 112459 := by
  apply prime_of_checked 112459 2 [2,3,18743] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 112459)^((112459-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 112459)^((112459-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18743 : (2 : ZMod 112459)^((112459-1)/18743)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_18743,h18743,True.intro⟩

theorem prime_2024263 : Nat.Prime 2024263 := by
  apply prime_of_checked 2024263 5 [2,3,3,112459] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2024263)^((2024263-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2024263)^((2024263-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h112459 : (5 : ZMod 2024263)^((2024263-1)/112459)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_112459,h112459,True.intro⟩

theorem prime_3000002299787 : Nat.Prime 3000002299787 := by
  apply prime_of_checked 3000002299787 2 [2,741011,2024263] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002299787)^((3000002299787-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h741011 : (2 : ZMod 3000002299787)^((3000002299787-1)/741011)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2024263 : (2 : ZMod 3000002299787)^((3000002299787-1)/2024263)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_741011,h741011,prime_2024263,h2024263,True.intro⟩

theorem prime_273281 : Nat.Prime 273281 := by
  apply prime_of_checked 273281 6 [2,2,2,2,2,2,2,5,7,61] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 273281)^((273281-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 273281)^((273281-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 273281)^((273281-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 273281)^((273281-1)/61)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_61,h61,True.intro⟩

theorem prime_7692313589 : Nat.Prime 7692313589 := by
  apply prime_of_checked 7692313589 2 [2,2,31,227,273281] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7692313589)^((7692313589-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 7692313589)^((7692313589-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 7692313589)^((7692313589-1)/227)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h273281 : (2 : ZMod 7692313589)^((7692313589-1)/273281)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_31,h31,prime_227,h227,prime_273281,h273281,True.intro⟩

theorem prime_3000002299711 : Nat.Prime 3000002299711 := by
  apply prime_of_checked 3000002299711 6 [2,3,5,13,7692313589] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000002299711)^((3000002299711-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000002299711)^((3000002299711-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3000002299711)^((3000002299711-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 3000002299711)^((3000002299711-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7692313589 : (6 : ZMod 3000002299711)^((3000002299711-1)/7692313589)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_13,h13,prime_7692313589,h7692313589,True.intro⟩

theorem prime_1162791589 : Nat.Prime 1162791589 := by
  apply prime_of_checked 1162791589 2 [2,2,3,7,23,59,101,101] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1162791589)^((1162791589-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1162791589)^((1162791589-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1162791589)^((1162791589-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1162791589)^((1162791589-1)/23)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 1162791589)^((1162791589-1)/59)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 1162791589)^((1162791589-1)/101)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_23,h23,prime_59,h59,prime_101,h101,prime_101,h101,True.intro⟩

end A154258.FourthWindowPrimes
