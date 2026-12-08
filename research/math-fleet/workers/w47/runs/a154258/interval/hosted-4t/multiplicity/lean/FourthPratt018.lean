import KernelPratt
import FourthPratt001
import FourthPratt006
import FourthPratt017
import FourthPratt005
import FourthPratt004
import FourthPratt008
import FourthPratt002
import FourthPratt003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_71941 : Nat.Prime 71941 := by
  apply prime_of_checked 71941 2 [2,2,3,5,11,109] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 71941)^((71941-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 71941)^((71941-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 71941)^((71941-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 71941)^((71941-1)/11)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 71941)^((71941-1)/109)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_11,h11,prime_109,h109,True.intro⟩

theorem prime_10869565691 : Nat.Prime 10869565691 := by
  apply prime_of_checked 10869565691 2 [2,5,29,521,71941] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10869565691)^((10869565691-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 10869565691)^((10869565691-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 10869565691)^((10869565691-1)/29)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h521 : (2 : ZMod 10869565691)^((10869565691-1)/521)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71941 : (2 : ZMod 10869565691)^((10869565691-1)/71941)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_29,h29,prime_521,h521,prime_71941,h71941,True.intro⟩

theorem prime_65217394147 : Nat.Prime 65217394147 := by
  apply prime_of_checked 65217394147 5 [2,3,10869565691] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 65217394147)^((65217394147-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 65217394147)^((65217394147-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10869565691 : (5 : ZMod 65217394147)^((65217394147-1)/10869565691)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_10869565691,h10869565691,True.intro⟩

theorem prime_3000000130763 : Nat.Prime 3000000130763 := by
  apply prime_of_checked 3000000130763 2 [2,23,65217394147] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000130763)^((3000000130763-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 3000000130763)^((3000000130763-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h65217394147 : (2 : ZMod 3000000130763)^((3000000130763-1)/65217394147)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_65217394147,h65217394147,True.intro⟩

theorem prime_71191 : Nat.Prime 71191 := by
  apply prime_of_checked 71191 3 [2,3,3,5,7,113] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 71191)^((71191-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 71191)^((71191-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 71191)^((71191-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 71191)^((71191-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (3 : ZMod 71191)^((71191-1)/113)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_113,h113,True.intro⟩

theorem prime_31250001361 : Nat.Prime 31250001361 := by
  apply prime_of_checked 31250001361 14 [2,2,2,2,3,5,31,59,71191] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 31250001361)^((31250001361-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 31250001361)^((31250001361-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 31250001361)^((31250001361-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (14 : ZMod 31250001361)^((31250001361-1)/31)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (14 : ZMod 31250001361)^((31250001361-1)/59)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71191 : (14 : ZMod 31250001361)^((31250001361-1)/71191)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_31,h31,prime_59,h59,prime_71191,h71191,True.intro⟩

theorem prime_500000021777 : Nat.Prime 500000021777 := by
  apply prime_of_checked 500000021777 3 [2,2,2,2,31250001361] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 500000021777)^((500000021777-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31250001361 : (3 : ZMod 500000021777)^((500000021777-1)/31250001361)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_31250001361,h31250001361,True.intro⟩

theorem prime_3000000130663 : Nat.Prime 3000000130663 := by
  apply prime_of_checked 3000000130663 3 [2,3,500000021777] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000130663)^((3000000130663-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000000130663)^((3000000130663-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000021777 : (3 : ZMod 3000000130663)^((3000000130663-1)/500000021777)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000021777,h500000021777,True.intro⟩

theorem prime_3571 : Nat.Prime 3571 := by
  decide +kernel

theorem prime_17467 : Nat.Prime 17467 := by
  apply prime_of_checked 17467 3 [2,3,41,71] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 17467)^((17467-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 17467)^((17467-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 17467)^((17467-1)/41)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 17467)^((17467-1)/71)≠1 := power_ne_one [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_41,h41,prime_71,h71,True.intro⟩

theorem prime_104803 : Nat.Prime 104803 := by
  apply prime_of_checked 104803 3 [2,3,17467] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 104803)^((104803-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 104803)^((104803-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17467 : (3 : ZMod 104803)^((104803-1)/17467)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17467,h17467,True.intro⟩

theorem prime_1497006053 : Nat.Prime 1497006053 := by
  apply prime_of_checked 1497006053 2 [2,2,3571,104803] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1497006053)^((1497006053-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3571 : (2 : ZMod 1497006053)^((1497006053-1)/3571)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h104803 : (2 : ZMod 1497006053)^((1497006053-1)/104803)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3571,h3571,prime_104803,h104803,True.intro⟩

theorem prime_3000000130213 : Nat.Prime 3000000130213 := by
  apply prime_of_checked 3000000130213 5 [2,2,3,167,1497006053] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000130213)^((3000000130213-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000130213)^((3000000130213-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (5 : ZMod 3000000130213)^((3000000130213-1)/167)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1497006053 : (5 : ZMod 3000000130213)^((3000000130213-1)/1497006053)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_167,h167,prime_1497006053,h1497006053,True.intro⟩

theorem prime_823 : Nat.Prime 823 := by
  decide +kernel

theorem prime_2753759 : Nat.Prime 2753759 := by
  apply prime_of_checked 2753759 7 [2,7,239,823] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2753759)^((2753759-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 2753759)^((2753759-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (7 : ZMod 2753759)^((2753759-1)/239)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h823 : (7 : ZMod 2753759)^((2753759-1)/823)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_239,h239,prime_823,h823,True.intro⟩

theorem prime_3000000129781 : Nat.Prime 3000000129781 := by
  apply prime_of_checked 3000000129781 6 [2,2,3,5,67,271,2753759] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000000129781)^((3000000129781-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000000129781)^((3000000129781-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3000000129781)^((3000000129781-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (6 : ZMod 3000000129781)^((3000000129781-1)/67)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (6 : ZMod 3000000129781)^((3000000129781-1)/271)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2753759 : (6 : ZMod 3000000129781)^((3000000129781-1)/2753759)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_67,h67,prime_271,h271,prime_2753759,h2753759,True.intro⟩

theorem prime_26573 : Nat.Prime 26573 := by
  apply prime_of_checked 26573 2 [2,2,7,13,73] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 26573)^((26573-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 26573)^((26573-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 26573)^((26573-1)/13)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 26573)^((26573-1)/73)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_13,h13,prime_73,h73,True.intro⟩

theorem prime_581941 : Nat.Prime 581941 := by
  apply prime_of_checked 581941 7 [2,2,3,3,5,53,61] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 581941)^((581941-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 581941)^((581941-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 581941)^((581941-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (7 : ZMod 581941)^((581941-1)/53)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (7 : ZMod 581941)^((581941-1)/61)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_53,h53,prime_61,h61,True.intro⟩

theorem prime_3000000129443 : Nat.Prime 3000000129443 := by
  apply prime_of_checked 3000000129443 2 [2,97,26573,581941] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000129443)^((3000000129443-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 3000000129443)^((3000000129443-1)/97)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h26573 : (2 : ZMod 3000000129443)^((3000000129443-1)/26573)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h581941 : (2 : ZMod 3000000129443)^((3000000129443-1)/581941)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_97,h97,prime_26573,h26573,prime_581941,h581941,True.intro⟩

theorem prime_384847 : Nat.Prime 384847 := by
  apply prime_of_checked 384847 6 [2,3,7,7,7,11,17] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 384847)^((384847-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 384847)^((384847-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 384847)^((384847-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 384847)^((384847-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 384847)^((384847-1)/17)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_7,h7,prime_11,h11,prime_17,h17,True.intro⟩

theorem prime_8053 : Nat.Prime 8053 := by
  decide +kernel

theorem prime_3897653 : Nat.Prime 3897653 := by
  apply prime_of_checked 3897653 2 [2,2,11,11,8053] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3897653)^((3897653-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3897653)^((3897653-1)/11)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8053 : (2 : ZMod 3897653)^((3897653-1)/8053)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_11,h11,prime_8053,h8053,True.intro⟩

theorem prime_3000000128183 : Nat.Prime 3000000128183 := by
  apply prime_of_checked 3000000128183 5 [2,384847,3897653] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000128183)^((3000000128183-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h384847 : (5 : ZMod 3000000128183)^((3000000128183-1)/384847)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3897653 : (5 : ZMod 3000000128183)^((3000000128183-1)/3897653)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_384847,h384847,prime_3897653,h3897653,True.intro⟩

theorem prime_676297 : Nat.Prime 676297 := by
  apply prime_of_checked 676297 10 [2,2,2,3,3,3,31,101] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 676297)^((676297-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 676297)^((676297-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (10 : ZMod 676297)^((676297-1)/31)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (10 : ZMod 676297)^((676297-1)/101)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_31,h31,prime_101,h101,True.intro⟩

theorem prime_4057783 : Nat.Prime 4057783 := by
  apply prime_of_checked 4057783 3 [2,3,676297] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 4057783)^((4057783-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4057783)^((4057783-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h676297 : (3 : ZMod 4057783)^((4057783-1)/676297)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_676297,h676297,True.intro⟩

theorem prime_4918032997 : Nat.Prime 4918032997 := by
  apply prime_of_checked 4918032997 5 [2,2,3,101,4057783] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 4918032997)^((4918032997-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4918032997)^((4918032997-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (5 : ZMod 4918032997)^((4918032997-1)/101)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4057783 : (5 : ZMod 4918032997)^((4918032997-1)/4057783)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_101,h101,prime_4057783,h4057783,True.intro⟩

theorem prime_3000000128171 : Nat.Prime 3000000128171 := by
  apply prime_of_checked 3000000128171 2 [2,5,61,4918032997] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000128171)^((3000000128171-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000000128171)^((3000000128171-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 3000000128171)^((3000000128171-1)/61)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4918032997 : (2 : ZMod 3000000128171)^((3000000128171-1)/4918032997)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_61,h61,prime_4918032997,h4918032997,True.intro⟩

theorem prime_6653 : Nat.Prime 6653 := by
  decide +kernel

theorem prime_76522807 : Nat.Prime 76522807 := by
  apply prime_of_checked 76522807 3 [2,3,3,3,3,71,6653] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 76522807)^((76522807-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 76522807)^((76522807-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 76522807)^((76522807-1)/71)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6653 : (3 : ZMod 76522807)^((76522807-1)/6653)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_71,h71,prime_6653,h6653,True.intro⟩

theorem prime_1377410527 : Nat.Prime 1377410527 := by
  apply prime_of_checked 1377410527 3 [2,3,3,76522807] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1377410527)^((1377410527-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1377410527)^((1377410527-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h76522807 : (3 : ZMod 1377410527)^((1377410527-1)/76522807)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_76522807,h76522807,True.intro⟩

theorem prime_3000000127807 : Nat.Prime 3000000127807 := by
  apply prime_of_checked 3000000127807 3 [2,3,3,11,11,1377410527] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000127807)^((3000000127807-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000000127807)^((3000000127807-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 3000000127807)^((3000000127807-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1377410527 : (3 : ZMod 3000000127807)^((3000000127807-1)/1377410527)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_11,h11,prime_1377410527,h1377410527,True.intro⟩

theorem prime_1409 : Nat.Prime 1409 := by
  decide +kernel

theorem prime_569 : Nat.Prime 569 := by
  decide +kernel

theorem prime_1635307 : Nat.Prime 1635307 := by
  apply prime_of_checked 1635307 2 [2,3,479,569] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1635307)^((1635307-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1635307)^((1635307-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h479 : (2 : ZMod 1635307)^((1635307-1)/479)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h569 : (2 : ZMod 1635307)^((1635307-1)/569)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_479,h479,prime_569,h569,True.intro⟩

end A154258.FourthWindowPrimes
