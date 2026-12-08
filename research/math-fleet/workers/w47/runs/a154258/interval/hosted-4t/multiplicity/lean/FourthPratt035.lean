import KernelPratt
import FourthPratt001
import FourthPratt034
import FourthPratt005
import FourthPratt003
import FourthPratt002
import FourthPratt026
import FourthPratt011
import FourthPratt028
import FourthPratt006
import FourthPratt017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_111959 : Nat.Prime 111959 := by
  apply prime_of_checked 111959 7 [2,7,11,727] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 111959)^((111959-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 111959)^((111959-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 111959)^((111959-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h727 : (7 : ZMod 111959)^((111959-1)/727)≠1 := power_ne_one [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_11,h11,prime_727,h727,True.intro⟩

theorem prime_2999939389739 : Nat.Prime 2999939389739 := by
  apply prime_of_checked 2999939389739 2 [2,47,61,4673,111959] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999939389739)^((2999939389739-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2999939389739)^((2999939389739-1)/47)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2999939389739)^((2999939389739-1)/61)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4673 : (2 : ZMod 2999939389739)^((2999939389739-1)/4673)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h111959 : (2 : ZMod 2999939389739)^((2999939389739-1)/111959)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_61,h61,prime_4673,h4673,prime_111959,h111959,True.intro⟩

theorem prime_55001 : Nat.Prime 55001 := by
  apply prime_of_checked 55001 3 [2,2,2,5,5,5,5,11] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 55001)^((55001-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 55001)^((55001-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 55001)^((55001-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_5,h5,prime_11,h11,True.intro⟩

theorem prime_299993934337 : Nat.Prime 299993934337 := by
  apply prime_of_checked 299993934337 5 [2,2,2,2,2,2,2,2,2,3,53,67,55001] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 299993934337)^((299993934337-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 299993934337)^((299993934337-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 299993934337)^((299993934337-1)/53)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 299993934337)^((299993934337-1)/67)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h55001 : (5 : ZMod 299993934337)^((299993934337-1)/55001)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_53,h53,prime_67,h67,prime_55001,h55001,True.intro⟩

theorem prime_2999939343371 : Nat.Prime 2999939343371 := by
  apply prime_of_checked 2999939343371 6 [2,5,299993934337] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999939343371)^((2999939343371-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2999939343371)^((2999939343371-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h299993934337 : (6 : ZMod 2999939343371)^((2999939343371-1)/299993934337)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_299993934337,h299993934337,True.intro⟩

theorem prime_4721 : Nat.Prime 4721 := by
  decide +kernel

theorem prime_262921933 : Nat.Prime 262921933 := by
  apply prime_of_checked 262921933 2 [2,2,3,3,7,13,17,4721] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 262921933)^((262921933-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 262921933)^((262921933-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 262921933)^((262921933-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 262921933)^((262921933-1)/13)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 262921933)^((262921933-1)/17)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4721 : (2 : ZMod 262921933)^((262921933-1)/4721)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_13,h13,prime_17,h17,prime_4721,h4721,True.intro⟩

theorem prime_2999939255531 : Nat.Prime 2999939255531 := by
  apply prime_of_checked 2999939255531 6 [2,5,7,163,262921933] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999939255531)^((2999939255531-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2999939255531)^((2999939255531-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2999939255531)^((2999939255531-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (6 : ZMod 2999939255531)^((2999939255531-1)/163)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h262921933 : (6 : ZMod 2999939255531)^((2999939255531-1)/262921933)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_163,h163,prime_262921933,h262921933,True.intro⟩

theorem prime_379777 : Nat.Prime 379777 := by
  apply prime_of_checked 379777 5 [2,2,2,2,2,2,2,3,23,43] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 379777)^((379777-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 379777)^((379777-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 379777)^((379777-1)/23)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 379777)^((379777-1)/43)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_23,h23,prime_43,h43,True.intro⟩

theorem prime_1213 : Nat.Prime 1213 := by
  decide +kernel

theorem prime_987383 : Nat.Prime 987383 := by
  apply prime_of_checked 987383 5 [2,11,37,1213] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 987383)^((987383-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 987383)^((987383-1)/11)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 987383)^((987383-1)/37)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1213 : (5 : ZMod 987383)^((987383-1)/1213)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_37,h37,prime_1213,h1213,True.intro⟩

theorem prime_2999882828729 : Nat.Prime 2999882828729 := by
  apply prime_of_checked 2999882828729 3 [2,2,2,379777,987383] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999882828729)^((2999882828729-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379777 : (3 : ZMod 2999882828729)^((2999882828729-1)/379777)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h987383 : (3 : ZMod 2999882828729)^((2999882828729-1)/987383)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_379777,h379777,prime_987383,h987383,True.intro⟩

theorem prime_953 : Nat.Prime 953 := by
  decide +kernel

theorem prime_2293 : Nat.Prime 2293 := by
  decide +kernel

theorem prime_6557981 : Nat.Prime 6557981 := by
  apply prime_of_checked 6557981 2 [2,2,5,11,13,2293] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6557981)^((6557981-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 6557981)^((6557981-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 6557981)^((6557981-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 6557981)^((6557981-1)/13)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2293 : (2 : ZMod 6557981)^((6557981-1)/2293)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_13,h13,prime_2293,h2293,True.intro⟩

theorem prime_2999882828641 : Nat.Prime 2999882828641 := by
  apply prime_of_checked 2999882828641 7 [2,2,2,2,2,3,5,953,6557981] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999882828641)^((2999882828641-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999882828641)^((2999882828641-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2999882828641)^((2999882828641-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h953 : (7 : ZMod 2999882828641)^((2999882828641-1)/953)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6557981 : (7 : ZMod 2999882828641)^((2999882828641-1)/6557981)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_953,h953,prime_6557981,h6557981,True.intro⟩

theorem prime_380753 : Nat.Prime 380753 := by
  apply prime_of_checked 380753 3 [2,2,2,2,53,449] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 380753)^((380753-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 380753)^((380753-1)/53)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h449 : (3 : ZMod 380753)^((380753-1)/449)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_53,h53,prime_449,h449,True.intro⟩

theorem prime_62497558927 : Nat.Prime 62497558927 := by
  apply prime_of_checked 62497558927 5 [2,3,3,11,829,380753] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 62497558927)^((62497558927-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 62497558927)^((62497558927-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 62497558927)^((62497558927-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h829 : (5 : ZMod 62497558927)^((62497558927-1)/829)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h380753 : (5 : ZMod 62497558927)^((62497558927-1)/380753)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_829,h829,prime_380753,h380753,True.intro⟩

theorem prime_2999882828497 : Nat.Prime 2999882828497 := by
  apply prime_of_checked 2999882828497 10 [2,2,2,2,3,62497558927] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2999882828497)^((2999882828497-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2999882828497)^((2999882828497-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h62497558927 : (10 : ZMod 2999882828497)^((2999882828497-1)/62497558927)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_62497558927,h62497558927,True.intro⟩

theorem prime_78059 : Nat.Prime 78059 := by
  apply prime_of_checked 78059 2 [2,31,1259] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 78059)^((78059-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 78059)^((78059-1)/31)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1259 : (2 : ZMod 78059)^((78059-1)/1259)≠1 := power_ne_one [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_1259,h1259,True.intro⟩

theorem prime_156119 : Nat.Prime 156119 := by
  apply prime_of_checked 156119 13 [2,78059] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 156119)^((156119-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h78059 : (13 : ZMod 156119)^((156119-1)/78059)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_78059,h78059,True.intro⟩

theorem prime_269773633 : Nat.Prime 269773633 := by
  apply prime_of_checked 269773633 5 [2,2,2,2,2,2,3,3,3,156119] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 269773633)^((269773633-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 269773633)^((269773633-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h156119 : (5 : ZMod 269773633)^((269773633-1)/156119)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_156119,h156119,True.intro⟩

theorem prime_2697736331 : Nat.Prime 2697736331 := by
  apply prime_of_checked 2697736331 2 [2,5,269773633] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2697736331)^((2697736331-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2697736331)^((2697736331-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269773633 : (2 : ZMod 2697736331)^((2697736331-1)/269773633)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_269773633,h269773633,True.intro⟩

theorem prime_2999882800073 : Nat.Prime 2999882800073 := by
  apply prime_of_checked 2999882800073 3 [2,2,2,139,2697736331] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999882800073)^((2999882800073-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 2999882800073)^((2999882800073-1)/139)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2697736331 : (3 : ZMod 2999882800073)^((2999882800073-1)/2697736331)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_139,h139,prime_2697736331,h2697736331,True.intro⟩

theorem prime_3919 : Nat.Prime 3919 := by
  decide +kernel

theorem prime_7798811 : Nat.Prime 7798811 := by
  apply prime_of_checked 7798811 2 [2,5,199,3919] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7798811)^((7798811-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 7798811)^((7798811-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 7798811)^((7798811-1)/199)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3919 : (2 : ZMod 7798811)^((7798811-1)/3919)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_199,h199,prime_3919,h3919,True.intro⟩

theorem prime_249561953 : Nat.Prime 249561953 := by
  apply prime_of_checked 249561953 3 [2,2,2,2,2,7798811] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 249561953)^((249561953-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7798811 : (3 : ZMod 249561953)^((249561953-1)/7798811)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7798811,h7798811,True.intro⟩

theorem prime_2999734675061 : Nat.Prime 2999734675061 := by
  apply prime_of_checked 2999734675061 2 [2,2,5,601,249561953] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999734675061)^((2999734675061-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999734675061)^((2999734675061-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h601 : (2 : ZMod 2999734675061)^((2999734675061-1)/601)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h249561953 : (2 : ZMod 2999734675061)^((2999734675061-1)/249561953)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_601,h601,prime_249561953,h249561953,True.intro⟩

theorem prime_1951 : Nat.Prime 1951 := by
  decide +kernel

theorem prime_1623233 : Nat.Prime 1623233 := by
  apply prime_of_checked 1623233 3 [2,2,2,2,2,2,13,1951] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1623233)^((1623233-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1623233)^((1623233-1)/13)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1951 : (3 : ZMod 1623233)^((1623233-1)/1951)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_1951,h1951,True.intro⟩

theorem prime_973939801 : Nat.Prime 973939801 := by
  apply prime_of_checked 973939801 11 [2,2,2,3,5,5,1623233] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 973939801)^((973939801-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 973939801)^((973939801-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 973939801)^((973939801-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1623233 : (11 : ZMod 973939801)^((973939801-1)/1623233)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_1623233,h1623233,True.intro⟩

theorem prime_21426675623 : Nat.Prime 21426675623 := by
  apply prime_of_checked 21426675623 10 [2,11,973939801] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 21426675623)^((21426675623-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 21426675623)^((21426675623-1)/11)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h973939801 : (10 : ZMod 21426675623)^((21426675623-1)/973939801)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_973939801,h973939801,True.intro⟩

theorem prime_2999734587221 : Nat.Prime 2999734587221 := by
  apply prime_of_checked 2999734587221 2 [2,2,5,7,21426675623] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999734587221)^((2999734587221-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999734587221)^((2999734587221-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999734587221)^((2999734587221-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21426675623 : (2 : ZMod 2999734587221)^((2999734587221-1)/21426675623)≠1 := power_ne_one [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_21426675623,h21426675623,True.intro⟩

theorem prime_6079 : Nat.Prime 6079 := by
  decide +kernel

theorem prime_389057 : Nat.Prime 389057 := by
  apply prime_of_checked 389057 3 [2,2,2,2,2,2,6079] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 389057)^((389057-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6079 : (3 : ZMod 389057)^((389057-1)/6079)≠1 := power_ne_one [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_6079,h6079,True.intro⟩

theorem prime_8237 : Nat.Prime 8237 := by
  decide +kernel

end A154258.FourthWindowPrimes
