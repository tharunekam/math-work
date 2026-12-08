import KernelPratt
import FourthPratt001
import FourthPratt002
import FourthPratt020
import FourthPratt006
import FourthPratt004
import FourthPratt012
import FourthPratt003
import FourthPratt005
import FourthPratt018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999997580711 : Nat.Prime 2999997580711 := by
  apply prime_of_checked 2999997580711 6 [2,3,5,13,73,4229,24917] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999997580711)^((2999997580711-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2999997580711)^((2999997580711-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2999997580711)^((2999997580711-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 2999997580711)^((2999997580711-1)/13)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (6 : ZMod 2999997580711)^((2999997580711-1)/73)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4229 : (6 : ZMod 2999997580711)^((2999997580711-1)/4229)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24917 : (6 : ZMod 2999997580711)^((2999997580711-1)/24917)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_13,h13,prime_73,h73,prime_4229,h4229,prime_24917,h24917,True.intro⟩

theorem prime_1361 : Nat.Prime 1361 := by
  decide +kernel

theorem prime_337529 : Nat.Prime 337529 := by
  apply prime_of_checked 337529 3 [2,2,2,31,1361] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 337529)^((337529-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 337529)^((337529-1)/31)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1361 : (3 : ZMod 337529)^((337529-1)/1361)≠1 := power_ne_one [false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_31,h31,prime_1361,h1361,True.intro⟩

theorem prime_61723 : Nat.Prime 61723 := by
  apply prime_of_checked 61723 5 [2,3,3,3,3,3,127] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 61723)^((61723-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 61723)^((61723-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (5 : ZMod 61723)^((61723-1)/127)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_127,h127,True.intro⟩

theorem prime_1481353 : Nat.Prime 1481353 := by
  apply prime_of_checked 1481353 5 [2,2,2,3,61723] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1481353)^((1481353-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1481353)^((1481353-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61723 : (5 : ZMod 1481353)^((1481353-1)/61723)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_61723,h61723,True.intro⟩

theorem prime_2999997580423 : Nat.Prime 2999997580423 := by
  apply prime_of_checked 2999997580423 3 [2,3,337529,1481353] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999997580423)^((2999997580423-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999997580423)^((2999997580423-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h337529 : (3 : ZMod 2999997580423)^((2999997580423-1)/337529)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1481353 : (3 : ZMod 2999997580423)^((2999997580423-1)/1481353)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_337529,h337529,prime_1481353,h1481353,True.intro⟩

theorem prime_165601 : Nat.Prime 165601 := by
  apply prime_of_checked 165601 22 [2,2,2,2,2,3,3,5,5,23] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (22 : ZMod 165601)^((165601-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 165601)^((165601-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 165601)^((165601-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (22 : ZMod 165601)^((165601-1)/23)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_23,h23,True.intro⟩

theorem prime_4493 : Nat.Prime 4493 := by
  decide +kernel

theorem prime_431329 : Nat.Prime 431329 := by
  apply prime_of_checked 431329 11 [2,2,2,2,2,3,4493] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 431329)^((431329-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 431329)^((431329-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4493 : (11 : ZMod 431329)^((431329-1)/4493)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_4493,h4493,True.intro⟩

theorem prime_2999997576619 : Nat.Prime 2999997576619 := by
  apply prime_of_checked 2999997576619 2 [2,3,7,165601,431329] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999997576619)^((2999997576619-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999997576619)^((2999997576619-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999997576619)^((2999997576619-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h165601 : (2 : ZMod 2999997576619)^((2999997576619-1)/165601)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h431329 : (2 : ZMod 2999997576619)^((2999997576619-1)/431329)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_165601,h165601,prime_431329,h431329,True.intro⟩

theorem prime_5107 : Nat.Prime 5107 := by
  decide +kernel

theorem prime_139333 : Nat.Prime 139333 := by
  apply prime_of_checked 139333 2 [2,2,3,17,683] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 139333)^((139333-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 139333)^((139333-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 139333)^((139333-1)/17)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h683 : (2 : ZMod 139333)^((139333-1)/683)≠1 := power_ne_one [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_683,h683,True.intro⟩

theorem prime_2999994428297 : Nat.Prime 2999994428297 := by
  apply prime_of_checked 2999994428297 3 [2,2,2,17,31,5107,139333] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999994428297)^((2999994428297-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2999994428297)^((2999994428297-1)/17)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2999994428297)^((2999994428297-1)/31)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5107 : (3 : ZMod 2999994428297)^((2999994428297-1)/5107)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139333 : (3 : ZMod 2999994428297)^((2999994428297-1)/139333)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_17,h17,prime_31,h31,prime_5107,h5107,prime_139333,h139333,True.intro⟩

theorem prime_177889 : Nat.Prime 177889 := by
  apply prime_of_checked 177889 7 [2,2,2,2,2,3,17,109] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 177889)^((177889-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 177889)^((177889-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 177889)^((177889-1)/17)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (7 : ZMod 177889)^((177889-1)/109)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_109,h109,True.intro⟩

theorem prime_7207 : Nat.Prime 7207 := by
  decide +kernel

theorem prime_936911 : Nat.Prime 936911 := by
  apply prime_of_checked 936911 17 [2,5,13,7207] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 936911)^((936911-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 936911)^((936911-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 936911)^((936911-1)/13)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7207 : (17 : ZMod 936911)^((936911-1)/7207)≠1 := power_ne_one [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_13,h13,prime_7207,h7207,True.intro⟩

theorem prime_2999990895823 : Nat.Prime 2999990895823 := by
  apply prime_of_checked 2999990895823 3 [2,3,3,177889,936911] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999990895823)^((2999990895823-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999990895823)^((2999990895823-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h177889 : (3 : ZMod 2999990895823)^((2999990895823-1)/177889)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h936911 : (3 : ZMod 2999990895823)^((2999990895823-1)/936911)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_177889,h177889,prime_936911,h936911,True.intro⟩

theorem prime_421 : Nat.Prime 421 := by
  decide +kernel

theorem prime_522883 : Nat.Prime 522883 := by
  apply prime_of_checked 522883 3 [2,3,3,3,23,421] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 522883)^((522883-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 522883)^((522883-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 522883)^((522883-1)/23)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (3 : ZMod 522883)^((522883-1)/421)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_23,h23,prime_421,h421,True.intro⟩

theorem prime_3562924763 : Nat.Prime 3562924763 := by
  apply prime_of_checked 3562924763 2 [2,3407,522883] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3562924763)^((3562924763-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3407 : (2 : ZMod 3562924763)^((3562924763-1)/3407)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h522883 : (2 : ZMod 3562924763)^((3562924763-1)/522883)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3407,h3407,prime_522883,h522883,True.intro⟩

theorem prime_2999982650447 : Nat.Prime 2999982650447 := by
  apply prime_of_checked 2999982650447 5 [2,421,3562924763] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999982650447)^((2999982650447-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (5 : ZMod 2999982650447)^((2999982650447-1)/421)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3562924763 : (5 : ZMod 2999982650447)^((2999982650447-1)/3562924763)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_421,h421,prime_3562924763,h3562924763,True.intro⟩

theorem prime_69761 : Nat.Prime 69761 := by
  apply prime_of_checked 69761 3 [2,2,2,2,2,2,2,5,109] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 69761)^((69761-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 69761)^((69761-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 69761)^((69761-1)/109)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_109,h109,True.intro⟩

theorem prime_7013 : Nat.Prime 7013 := by
  decide +kernel

theorem prime_7167287 : Nat.Prime 7167287 := by
  apply prime_of_checked 7167287 5 [2,7,73,7013] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 7167287)^((7167287-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 7167287)^((7167287-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 7167287)^((7167287-1)/73)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7013 : (5 : ZMod 7167287)^((7167287-1)/7013)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_73,h73,prime_7013,h7013,True.intro⟩

theorem prime_2999982650443 : Nat.Prime 2999982650443 := by
  apply prime_of_checked 2999982650443 2 [2,3,69761,7167287] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999982650443)^((2999982650443-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999982650443)^((2999982650443-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h69761 : (2 : ZMod 2999982650443)^((2999982650443-1)/69761)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7167287 : (2 : ZMod 2999982650443)^((2999982650443-1)/7167287)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_69761,h69761,prime_7167287,h7167287,True.intro⟩

theorem prime_11621 : Nat.Prime 11621 := by
  apply prime_of_checked 11621 2 [2,2,5,7,83] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11621)^((11621-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 11621)^((11621-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 11621)^((11621-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 11621)^((11621-1)/83)≠1 := power_ne_one [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_83,h83,True.intro⟩

theorem prime_16763 : Nat.Prime 16763 := by
  apply prime_of_checked 16763 2 [2,17,17,29] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16763)^((16763-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 16763)^((16763-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 16763)^((16763-1)/29)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_17,h17,prime_29,h29,True.intro⟩

theorem prime_234683 : Nat.Prime 234683 := by
  apply prime_of_checked 234683 5 [2,7,16763] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 234683)^((234683-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 234683)^((234683-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16763 : (5 : ZMod 234683)^((234683-1)/16763)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_16763,h16763,True.intro⟩

theorem prime_469367 : Nat.Prime 469367 := by
  apply prime_of_checked 469367 5 [2,234683] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 469367)^((469367-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h234683 : (5 : ZMod 469367)^((469367-1)/234683)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_234683,h234683,True.intro⟩

theorem prime_2999982648851 : Nat.Prime 2999982648851 := by
  apply prime_of_checked 2999982648851 2 [2,5,5,11,11621,469367] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999982648851)^((2999982648851-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999982648851)^((2999982648851-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2999982648851)^((2999982648851-1)/11)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11621 : (2 : ZMod 2999982648851)^((2999982648851-1)/11621)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h469367 : (2 : ZMod 2999982648851)^((2999982648851-1)/469367)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_11,h11,prime_11621,h11621,prime_469367,h469367,True.intro⟩

theorem prime_947 : Nat.Prime 947 := by
  decide +kernel

theorem prime_9871 : Nat.Prime 9871 := by
  decide +kernel

theorem prime_2999982632737 : Nat.Prime 2999982632737 := by
  apply prime_of_checked 2999982632737 5 [2,2,2,2,2,3,947,3343,9871] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999982632737)^((2999982632737-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999982632737)^((2999982632737-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h947 : (5 : ZMod 2999982632737)^((2999982632737-1)/947)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3343 : (5 : ZMod 2999982632737)^((2999982632737-1)/3343)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9871 : (5 : ZMod 2999982632737)^((2999982632737-1)/9871)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_947,h947,prime_3343,h3343,prime_9871,h9871,True.intro⟩

theorem prime_88261 : Nat.Prime 88261 := by
  apply prime_of_checked 88261 2 [2,2,3,5,1471] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 88261)^((88261-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 88261)^((88261-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 88261)^((88261-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1471 : (2 : ZMod 88261)^((88261-1)/1471)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_1471,h1471,True.intro⟩

theorem prime_260369951 : Nat.Prime 260369951 := by
  apply prime_of_checked 260369951 7 [2,5,5,59,88261] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 260369951)^((260369951-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 260369951)^((260369951-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 260369951)^((260369951-1)/59)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h88261 : (7 : ZMod 260369951)^((260369951-1)/88261)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_59,h59,prime_88261,h88261,True.intro⟩

theorem prime_2999982575423 : Nat.Prime 2999982575423 := by
  apply prime_of_checked 2999982575423 5 [2,7,823,260369951] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999982575423)^((2999982575423-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2999982575423)^((2999982575423-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h823 : (5 : ZMod 2999982575423)^((2999982575423-1)/823)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h260369951 : (5 : ZMod 2999982575423)^((2999982575423-1)/260369951)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_823,h823,prime_260369951,h260369951,True.intro⟩

theorem prime_1433 : Nat.Prime 1433 := by
  decide +kernel

theorem prime_1861 : Nat.Prime 1861 := by
  decide +kernel

theorem prime_346147 : Nat.Prime 346147 := by
  apply prime_of_checked 346147 3 [2,3,31,1861] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 346147)^((346147-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 346147)^((346147-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 346147)^((346147-1)/31)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1861 : (3 : ZMod 346147)^((346147-1)/1861)≠1 := power_ne_one [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_1861,h1861,True.intro⟩

end A154258.FourthWindowPrimes
