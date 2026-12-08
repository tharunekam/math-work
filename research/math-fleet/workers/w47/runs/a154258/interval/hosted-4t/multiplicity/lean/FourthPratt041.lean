import KernelPratt
import FourthPratt001
import FourthPratt040
import FourthPratt003
import FourthPratt017
import FourthPratt033
import FourthPratt038
import FourthPratt008
import FourthPratt010
import FourthPratt002
import FourthPratt006
import FourthPratt011
import FourthPratt005
import FourthPratt009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2307712053389 : Nat.Prime 2307712053389 := by
  apply prime_of_checked 2307712053389 2 [2,2,7,82418287621] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2307712053389)^((2307712053389-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2307712053389)^((2307712053389-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h82418287621 : (2 : ZMod 2307712053389)^((2307712053389-1)/82418287621)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_82418287621,h82418287621,True.intro⟩

theorem prime_16808503 : Nat.Prime 16808503 := by
  apply prime_of_checked 16808503 3 [2,3,19,283,521] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 16808503)^((16808503-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 16808503)^((16808503-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 16808503)^((16808503-1)/19)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 16808503)^((16808503-1)/283)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h521 : (3 : ZMod 16808503)^((16808503-1)/521)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_283,h283,prime_521,h521,True.intro⟩

theorem prime_2307672993877 : Nat.Prime 2307672993877 := by
  apply prime_of_checked 2307672993877 2 [2,2,3,17,673,16808503] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2307672993877)^((2307672993877-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2307672993877)^((2307672993877-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2307672993877)^((2307672993877-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h673 : (2 : ZMod 2307672993877)^((2307672993877-1)/673)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16808503 : (2 : ZMod 2307672993877)^((2307672993877-1)/16808503)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_673,h673,prime_16808503,h16808503,True.intro⟩

theorem prime_6553 : Nat.Prime 6553 := by
  decide +kernel

theorem prime_733937 : Nat.Prime 733937 := by
  apply prime_of_checked 733937 3 [2,2,2,2,7,6553] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 733937)^((733937-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 733937)^((733937-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6553 : (3 : ZMod 733937)^((733937-1)/6553)≠1 := power_ne_one [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_6553,h6553,True.intro⟩

theorem prime_212841731 : Nat.Prime 212841731 := by
  apply prime_of_checked 212841731 2 [2,5,29,733937] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 212841731)^((212841731-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 212841731)^((212841731-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 212841731)^((212841731-1)/29)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h733937 : (2 : ZMod 212841731)^((212841731-1)/733937)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_29,h29,prime_733937,h733937,True.intro⟩

theorem prime_2043280617601 : Nat.Prime 2043280617601 := by
  apply prime_of_checked 2043280617601 21 [2,2,2,2,2,2,2,3,5,5,212841731] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (21 : ZMod 2043280617601)^((2043280617601-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 2043280617601)^((2043280617601-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (21 : ZMod 2043280617601)^((2043280617601-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h212841731 : (21 : ZMod 2043280617601)^((2043280617601-1)/212841731)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_212841731,h212841731,True.intro⟩

theorem prime_971 : Nat.Prime 971 := by
  decide +kernel

theorem prime_19421 : Nat.Prime 19421 := by
  apply prime_of_checked 19421 3 [2,2,5,971] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 19421)^((19421-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 19421)^((19421-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h971 : (3 : ZMod 19421)^((19421-1)/971)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_971,h971,True.intro⟩

theorem prime_665130409 : Nat.Prime 665130409 := by
  apply prime_of_checked 665130409 17 [2,2,2,3,1427,19421] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 665130409)^((665130409-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 665130409)^((665130409-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1427 : (17 : ZMod 665130409)^((665130409-1)/1427)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19421 : (17 : ZMod 665130409)^((665130409-1)/19421)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1427,h1427,prime_19421,h19421,True.intro⟩

theorem prime_2043280616449 : Nat.Prime 2043280616449 := by
  apply prime_of_checked 2043280616449 11 [2,2,2,2,2,2,2,2,2,2,3,665130409] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2043280616449)^((2043280616449-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2043280616449)^((2043280616449-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h665130409 : (11 : ZMod 2043280616449)^((2043280616449-1)/665130409)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_665130409,h665130409,True.intro⟩

theorem prime_59833 : Nat.Prime 59833 := by
  apply prime_of_checked 59833 5 [2,2,2,3,3,3,277] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 59833)^((59833-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 59833)^((59833-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (5 : ZMod 59833)^((59833-1)/277)≠1 := power_ne_one [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_277,h277,True.intro⟩

theorem prime_239333 : Nat.Prime 239333 := by
  apply prime_of_checked 239333 2 [2,2,59833] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 239333)^((239333-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59833 : (2 : ZMod 239333)^((239333-1)/59833)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_59833,h59833,True.intro⟩

theorem prime_304907 : Nat.Prime 304907 := by
  apply prime_of_checked 304907 2 [2,7,29,751] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 304907)^((304907-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 304907)^((304907-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 304907)^((304907-1)/29)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (2 : ZMod 304907)^((304907-1)/751)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_29,h29,prime_751,h751,True.intro⟩

theorem prime_2043280596869 : Nat.Prime 2043280596869 := by
  apply prime_of_checked 2043280596869 2 [2,2,7,239333,304907] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2043280596869)^((2043280596869-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2043280596869)^((2043280596869-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h239333 : (2 : ZMod 2043280596869)^((2043280596869-1)/239333)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h304907 : (2 : ZMod 2043280596869)^((2043280596869-1)/304907)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_239333,h239333,prime_304907,h304907,True.intro⟩

theorem prime_1637 : Nat.Prime 1637 := by
  decide +kernel

theorem prime_5861 : Nat.Prime 5861 := by
  decide +kernel

theorem prime_17747 : Nat.Prime 17747 := by
  apply prime_of_checked 17747 2 [2,19,467] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17747)^((17747-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 17747)^((17747-1)/19)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h467 : (2 : ZMod 17747)^((17747-1)/467)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_467,h467,True.intro⟩

theorem prime_2043273940549 : Nat.Prime 2043273940549 := by
  apply prime_of_checked 2043273940549 2 [2,2,3,1637,5861,17747] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2043273940549)^((2043273940549-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2043273940549)^((2043273940549-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1637 : (2 : ZMod 2043273940549)^((2043273940549-1)/1637)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5861 : (2 : ZMod 2043273940549)^((2043273940549-1)/5861)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17747 : (2 : ZMod 2043273940549)^((2043273940549-1)/17747)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1637,h1637,prime_5861,h5861,prime_17747,h17747,True.intro⟩

theorem prime_21407 : Nat.Prime 21407 := by
  apply prime_of_checked 21407 5 [2,7,11,139] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 21407)^((21407-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 21407)^((21407-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 21407)^((21407-1)/11)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 21407)^((21407-1)/139)≠1 := power_ne_one [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_11,h11,prime_139,h139,True.intro⟩

theorem prime_2043160802689 : Nat.Prime 2043160802689 := by
  apply prime_of_checked 2043160802689 11 [2,2,2,2,2,2,2,3,199,1249,21407] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2043160802689)^((2043160802689-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2043160802689)^((2043160802689-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (11 : ZMod 2043160802689)^((2043160802689-1)/199)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1249 : (11 : ZMod 2043160802689)^((2043160802689-1)/1249)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21407 : (11 : ZMod 2043160802689)^((2043160802689-1)/21407)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_199,h199,prime_1249,h1249,prime_21407,h21407,True.intro⟩

theorem prime_51284689 : Nat.Prime 51284689 := by
  apply prime_of_checked 51284689 19 [2,2,2,2,3,7,13,59,199] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 51284689)^((51284689-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 51284689)^((51284689-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (19 : ZMod 51284689)^((51284689-1)/7)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (19 : ZMod 51284689)^((51284689-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (19 : ZMod 51284689)^((51284689-1)/59)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (19 : ZMod 51284689)^((51284689-1)/199)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_59,h59,prime_199,h199,True.intro⟩

theorem prime_512846891 : Nat.Prime 512846891 := by
  apply prime_of_checked 512846891 6 [2,5,51284689] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 512846891)^((512846891-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 512846891)^((512846891-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h51284689 : (6 : ZMod 512846891)^((512846891-1)/51284689)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_51284689,h51284689,True.intro⟩

theorem prime_2041130626181 : Nat.Prime 2041130626181 := by
  apply prime_of_checked 2041130626181 2 [2,2,5,199,512846891] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2041130626181)^((2041130626181-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2041130626181)^((2041130626181-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 2041130626181)^((2041130626181-1)/199)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h512846891 : (2 : ZMod 2041130626181)^((2041130626181-1)/512846891)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_199,h199,prime_512846891,h512846891,True.intro⟩

theorem prime_13457 : Nat.Prime 13457 := by
  apply prime_of_checked 13457 3 [2,2,2,2,29,29] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 13457)^((13457-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 13457)^((13457-1)/29)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_29,h29,True.intro⟩

theorem prime_11617 : Nat.Prime 11617 := by
  apply prime_of_checked 11617 10 [2,2,2,2,2,3,11,11] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 11617)^((11617-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 11617)^((11617-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 11617)^((11617-1)/11)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_11,h11,True.intro⟩

theorem prime_8991559 : Nat.Prime 8991559 := by
  apply prime_of_checked 8991559 3 [2,3,3,43,11617] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 8991559)^((8991559-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8991559)^((8991559-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 8991559)^((8991559-1)/43)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11617 : (3 : ZMod 8991559)^((8991559-1)/11617)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_43,h43,prime_11617,h11617,True.intro⟩

theorem prime_1451992913557 : Nat.Prime 1451992913557 := by
  apply prime_of_checked 1451992913557 2 [2,2,3,13457,8991559] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1451992913557)^((1451992913557-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1451992913557)^((1451992913557-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13457 : (2 : ZMod 1451992913557)^((1451992913557-1)/13457)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8991559 : (2 : ZMod 1451992913557)^((1451992913557-1)/8991559)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_13457,h13457,prime_8991559,h8991559,True.intro⟩

theorem prime_9833 : Nat.Prime 9833 := by
  decide +kernel

theorem prime_468113 : Nat.Prime 468113 := by
  apply prime_of_checked 468113 3 [2,2,2,2,17,1721] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 468113)^((468113-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 468113)^((468113-1)/17)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1721 : (3 : ZMod 468113)^((468113-1)/1721)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_17,h17,prime_1721,h1721,True.intro⟩

theorem prime_1187562423283 : Nat.Prime 1187562423283 := by
  apply prime_of_checked 1187562423283 2 [2,3,43,9833,468113] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187562423283)^((1187562423283-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1187562423283)^((1187562423283-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1187562423283)^((1187562423283-1)/43)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9833 : (2 : ZMod 1187562423283)^((1187562423283-1)/9833)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h468113 : (2 : ZMod 1187562423283)^((1187562423283-1)/468113)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_43,h43,prime_9833,h9833,prime_468113,h468113,True.intro⟩

theorem prime_2297 : Nat.Prime 2297 := by
  decide +kernel

theorem prime_32159 : Nat.Prime 32159 := by
  apply prime_of_checked 32159 7 [2,7,2297] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 32159)^((32159-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 32159)^((32159-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2297 : (7 : ZMod 32159)^((32159-1)/2297)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_2297,h2297,True.intro⟩

theorem prime_231223211 : Nat.Prime 231223211 := by
  apply prime_of_checked 231223211 2 [2,5,719,32159] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 231223211)^((231223211-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 231223211)^((231223211-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (2 : ZMod 231223211)^((231223211-1)/719)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h32159 : (2 : ZMod 231223211)^((231223211-1)/32159)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_719,h719,prime_32159,h32159,True.intro⟩

theorem prime_1849785689 : Nat.Prime 1849785689 := by
  apply prime_of_checked 1849785689 3 [2,2,2,231223211] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1849785689)^((1849785689-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h231223211 : (3 : ZMod 1849785689)^((1849785689-1)/231223211)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_231223211,h231223211,True.intro⟩

end A154258.FourthWindowPrimes
