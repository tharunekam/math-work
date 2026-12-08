import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt019
import FourthPratt008
import FourthPratt003
import FourthPratt002
import FourthPratt006
import FourthPratt009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_3000000076687 : Nat.Prime 3000000076687 := by
  apply prime_of_checked 3000000076687 5 [2,3,3,61,2732240507] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000076687)^((3000000076687-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000076687)^((3000000076687-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 3000000076687)^((3000000076687-1)/61)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2732240507 : (5 : ZMod 3000000076687)^((3000000076687-1)/2732240507)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_61,h61,prime_2732240507,h2732240507,True.intro⟩

theorem prime_3001 : Nat.Prime 3001 := by
  decide +kernel

theorem prime_39019 : Nat.Prime 39019 := by
  apply prime_of_checked 39019 2 [2,3,7,929] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 39019)^((39019-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 39019)^((39019-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 39019)^((39019-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h929 : (2 : ZMod 39019)^((39019-1)/929)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_929,h929,True.intro⟩

theorem prime_300000000679 : Nat.Prime 300000000679 := by
  apply prime_of_checked 300000000679 6 [2,3,7,61,3001,39019] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 300000000679)^((300000000679-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 300000000679)^((300000000679-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 300000000679)^((300000000679-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 300000000679)^((300000000679-1)/61)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3001 : (6 : ZMod 300000000679)^((300000000679-1)/3001)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h39019 : (6 : ZMod 300000000679)^((300000000679-1)/39019)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_61,h61,prime_3001,h3001,prime_39019,h39019,True.intro⟩

theorem prime_3000000006791 : Nat.Prime 3000000006791 := by
  apply prime_of_checked 3000000006791 13 [2,5,300000000679] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3000000006791)^((3000000006791-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 3000000006791)^((3000000006791-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h300000000679 : (13 : ZMod 3000000006791)^((3000000006791-1)/300000000679)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_300000000679,h300000000679,True.intro⟩

theorem prime_5232041 : Nat.Prime 5232041 := by
  apply prime_of_checked 5232041 6 [2,2,2,5,11,11,23,47] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 5232041)^((5232041-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 5232041)^((5232041-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 5232041)^((5232041-1)/11)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 5232041)^((5232041-1)/23)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (6 : ZMod 5232041)^((5232041-1)/47)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_11,h11,prime_23,h23,prime_47,h47,True.intro⟩

theorem prime_2999999988991 : Nat.Prime 2999999988991 := by
  apply prime_of_checked 2999999988991 6 [2,3,3,5,23,277,5232041] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999999988991)^((2999999988991-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2999999988991)^((2999999988991-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2999999988991)^((2999999988991-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 2999999988991)^((2999999988991-1)/23)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h277 : (6 : ZMod 2999999988991)^((2999999988991-1)/277)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5232041 : (6 : ZMod 2999999988991)^((2999999988991-1)/5232041)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_23,h23,prime_277,h277,prime_5232041,h5232041,True.intro⟩

theorem prime_3923 : Nat.Prime 3923 := by
  decide +kernel

theorem prime_26821 : Nat.Prime 26821 := by
  apply prime_of_checked 26821 2 [2,2,3,3,5,149] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 26821)^((26821-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 26821)^((26821-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 26821)^((26821-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 26821)^((26821-1)/149)≠1 := power_ne_one [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_149,h149,True.intro⟩

theorem prime_1770187 : Nat.Prime 1770187 := by
  apply prime_of_checked 1770187 2 [2,3,11,26821] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1770187)^((1770187-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1770187)^((1770187-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1770187)^((1770187-1)/11)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26821 : (2 : ZMod 1770187)^((1770187-1)/26821)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_26821,h26821,True.intro⟩

theorem prime_10621123 : Nat.Prime 10621123 := by
  apply prime_of_checked 10621123 2 [2,3,1770187] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10621123)^((10621123-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10621123)^((10621123-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1770187 : (2 : ZMod 10621123)^((10621123-1)/1770187)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1770187,h1770187,True.intro⟩

theorem prime_42484493 : Nat.Prime 42484493 := by
  apply prime_of_checked 42484493 2 [2,2,10621123] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 42484493)^((42484493-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10621123 : (2 : ZMod 42484493)^((42484493-1)/10621123)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_10621123,h10621123,True.intro⟩

theorem prime_2999999988703 : Nat.Prime 2999999988703 := by
  apply prime_of_checked 2999999988703 5 [2,3,3,3923,42484493] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999988703)^((2999999988703-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999999988703)^((2999999988703-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3923 : (5 : ZMod 2999999988703)^((2999999988703-1)/3923)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h42484493 : (5 : ZMod 2999999988703)^((2999999988703-1)/42484493)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3923,h3923,prime_42484493,h42484493,True.intro⟩

theorem prime_107201 : Nat.Prime 107201 := by
  apply prime_of_checked 107201 7 [2,2,2,2,2,2,5,5,67] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 107201)^((107201-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 107201)^((107201-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 107201)^((107201-1)/67)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_67,h67,True.intro⟩

theorem prime_2221 : Nat.Prime 2221 := by
  decide +kernel

theorem prime_133261 : Nat.Prime 133261 := by
  apply prime_of_checked 133261 30 [2,2,3,5,2221] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (30 : ZMod 133261)^((133261-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (30 : ZMod 133261)^((133261-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (30 : ZMod 133261)^((133261-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2221 : (30 : ZMod 133261)^((133261-1)/2221)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_2221,h2221,True.intro⟩

theorem prime_2999999616811 : Nat.Prime 2999999616811 := by
  apply prime_of_checked 2999999616811 2 [2,3,5,7,107201,133261] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999616811)^((2999999616811-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999616811)^((2999999616811-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999999616811)^((2999999616811-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999999616811)^((2999999616811-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107201 : (2 : ZMod 2999999616811)^((2999999616811-1)/107201)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h133261 : (2 : ZMod 2999999616811)^((2999999616811-1)/133261)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_107201,h107201,prime_133261,h133261,True.intro⟩

theorem prime_1879 : Nat.Prime 1879 := by
  decide +kernel

theorem prime_3499 : Nat.Prime 3499 := by
  decide +kernel

theorem prime_7692306571 : Nat.Prime 7692306571 := by
  apply prime_of_checked 7692306571 2 [2,3,3,5,13,1879,3499] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7692306571)^((7692306571-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7692306571)^((7692306571-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 7692306571)^((7692306571-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 7692306571)^((7692306571-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1879 : (2 : ZMod 7692306571)^((7692306571-1)/1879)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3499 : (2 : ZMod 7692306571)^((7692306571-1)/3499)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_13,h13,prime_1879,h1879,prime_3499,h3499,True.intro⟩

theorem prime_2999999562691 : Nat.Prime 2999999562691 := by
  apply prime_of_checked 2999999562691 2 [2,3,5,13,7692306571] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999562691)^((2999999562691-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999562691)^((2999999562691-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999999562691)^((2999999562691-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999999562691)^((2999999562691-1)/13)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7692306571 : (2 : ZMod 2999999562691)^((2999999562691-1)/7692306571)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_13,h13,prime_7692306571,h7692306571,True.intro⟩

theorem prime_110017 : Nat.Prime 110017 := by
  apply prime_of_checked 110017 5 [2,2,2,2,2,2,3,3,191] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 110017)^((110017-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 110017)^((110017-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (5 : ZMod 110017)^((110017-1)/191)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_191,h191,True.intro⟩

theorem prime_660103 : Nat.Prime 660103 := by
  apply prime_of_checked 660103 6 [2,3,110017] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 660103)^((660103-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 660103)^((660103-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h110017 : (6 : ZMod 660103)^((660103-1)/110017)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_110017,h110017,True.intro⟩

theorem prime_367017269 : Nat.Prime 367017269 := by
  apply prime_of_checked 367017269 2 [2,2,139,660103] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 367017269)^((367017269-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 367017269)^((367017269-1)/139)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h660103 : (2 : ZMod 367017269)^((367017269-1)/660103)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_139,h139,prime_660103,h660103,True.intro⟩

theorem prime_2999999156807 : Nat.Prime 2999999156807 := by
  apply prime_of_checked 2999999156807 5 [2,61,67,367017269] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999156807)^((2999999156807-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 2999999156807)^((2999999156807-1)/61)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 2999999156807)^((2999999156807-1)/67)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367017269 : (5 : ZMod 2999999156807)^((2999999156807-1)/367017269)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_61,h61,prime_67,h67,prime_367017269,h367017269,True.intro⟩

theorem prime_26227 : Nat.Prime 26227 := by
  apply prime_of_checked 26227 3 [2,3,3,31,47] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 26227)^((26227-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 26227)^((26227-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 26227)^((26227-1)/31)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 26227)^((26227-1)/47)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_31,h31,prime_47,h47,True.intro⟩

theorem prime_839 : Nat.Prime 839 := by
  decide +kernel

theorem prime_8521 : Nat.Prime 8521 := by
  decide +kernel

theorem prime_57192953 : Nat.Prime 57192953 := by
  apply prime_of_checked 57192953 3 [2,2,2,839,8521] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 57192953)^((57192953-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h839 : (3 : ZMod 57192953)^((57192953-1)/839)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8521 : (3 : ZMod 57192953)^((57192953-1)/8521)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_839,h839,prime_8521,h8521,True.intro⟩

theorem prime_2999999156663 : Nat.Prime 2999999156663 := by
  apply prime_of_checked 2999999156663 5 [2,26227,57192953] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999156663)^((2999999156663-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h26227 : (5 : ZMod 2999999156663)^((2999999156663-1)/26227)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h57192953 : (5 : ZMod 2999999156663)^((2999999156663-1)/57192953)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_26227,h26227,prime_57192953,h57192953,True.intro⟩

theorem prime_11139493 : Nat.Prime 11139493 := by
  apply prime_of_checked 11139493 2 [2,2,3,7,13,101,101] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11139493)^((11139493-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11139493)^((11139493-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 11139493)^((11139493-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11139493)^((11139493-1)/13)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 11139493)^((11139493-1)/101)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_101,h101,prime_101,h101,True.intro⟩

theorem prime_5859373319 : Nat.Prime 5859373319 := by
  apply prime_of_checked 5859373319 7 [2,263,11139493] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 5859373319)^((5859373319-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (7 : ZMod 5859373319)^((5859373319-1)/263)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11139493 : (7 : ZMod 5859373319)^((5859373319-1)/11139493)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_263,h263,prime_11139493,h11139493,True.intro⟩

theorem prime_2999999139329 : Nat.Prime 2999999139329 := by
  apply prime_of_checked 2999999139329 3 [2,2,2,2,2,2,2,2,2,5859373319] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999999139329)^((2999999139329-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5859373319 : (3 : ZMod 2999999139329)^((2999999139329-1)/5859373319)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5859373319,h5859373319,True.intro⟩

theorem prime_4229 : Nat.Prime 4229 := by
  decide +kernel

theorem prime_6229 : Nat.Prime 6229 := by
  decide +kernel

theorem prime_24917 : Nat.Prime 24917 := by
  apply prime_of_checked 24917 2 [2,2,6229] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 24917)^((24917-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6229 : (2 : ZMod 24917)^((24917-1)/6229)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_6229,h6229,True.intro⟩

end A154258.FourthWindowPrimes
