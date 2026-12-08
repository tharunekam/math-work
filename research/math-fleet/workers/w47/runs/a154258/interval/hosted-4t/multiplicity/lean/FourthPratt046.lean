import KernelPratt
import FourthPratt001
import FourthPratt045
import FourthPratt012
import FourthPratt005
import FourthPratt002
import FourthPratt038
import FourthPratt006
import FourthPratt028
import FourthPratt003
import FourthPratt029
import FourthPratt014
import FourthPratt009
import FourthPratt037
import FourthPratt035
import FourthPratt004
import FourthPratt030
import FourthPratt013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_593261 : Nat.Prime 593261 := by
  apply prime_of_checked 593261 2 [2,2,5,29663] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 593261)^((593261-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 593261)^((593261-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29663 : (2 : ZMod 593261)^((593261-1)/29663)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_29663,h29663,True.intro⟩

theorem prime_142382641 : Nat.Prime 142382641 := by
  apply prime_of_checked 142382641 13 [2,2,2,2,3,5,593261] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 142382641)^((142382641-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 142382641)^((142382641-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 142382641)^((142382641-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h593261 : (13 : ZMod 142382641)^((142382641-1)/593261)≠1 := power_ne_one [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_593261,h593261,True.intro⟩

theorem prime_3000002245871 : Nat.Prime 3000002245871 := by
  apply prime_of_checked 3000002245871 11 [2,5,7,7,43,142382641] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 3000002245871)^((3000002245871-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 3000002245871)^((3000002245871-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 3000002245871)^((3000002245871-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (11 : ZMod 3000002245871)^((3000002245871-1)/43)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h142382641 : (11 : ZMod 3000002245871)^((3000002245871-1)/142382641)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_7,h7,prime_43,h43,prime_142382641,h142382641,True.intro⟩

theorem prime_7598251 : Nat.Prime 7598251 := by
  apply prime_of_checked 7598251 3 [2,3,3,5,5,5,11,307] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 7598251)^((7598251-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 7598251)^((7598251-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 7598251)^((7598251-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 7598251)^((7598251-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (3 : ZMod 7598251)^((7598251-1)/307)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_11,h11,prime_307,h307,True.intro⟩

theorem prime_3000002245829 : Nat.Prime 3000002245829 := by
  apply prime_of_checked 3000002245829 2 [2,2,7,59,239,7598251] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002245829)^((3000002245829-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000002245829)^((3000002245829-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 3000002245829)^((3000002245829-1)/59)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 3000002245829)^((3000002245829-1)/239)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7598251 : (2 : ZMod 3000002245829)^((3000002245829-1)/7598251)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_59,h59,prime_239,h239,prime_7598251,h7598251,True.intro⟩

theorem prime_2129 : Nat.Prime 2129 := by
  decide +kernel

theorem prime_55639 : Nat.Prime 55639 := by
  apply prime_of_checked 55639 3 [2,3,3,11,281] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 55639)^((55639-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 55639)^((55639-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 55639)^((55639-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (3 : ZMod 55639)^((55639-1)/281)≠1 := power_ne_one [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_281,h281,True.intro⟩

theorem prime_3000002245507 : Nat.Prime 3000002245507 := by
  apply prime_of_checked 3000002245507 3 [2,3,3,3,7,67,2129,55639] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002245507)^((3000002245507-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002245507)^((3000002245507-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3000002245507)^((3000002245507-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 3000002245507)^((3000002245507-1)/67)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2129 : (3 : ZMod 3000002245507)^((3000002245507-1)/2129)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h55639 : (3 : ZMod 3000002245507)^((3000002245507-1)/55639)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_67,h67,prime_2129,h2129,prime_55639,h55639,True.intro⟩

theorem prime_4217 : Nat.Prime 4217 := by
  decide +kernel

theorem prime_607249 : Nat.Prime 607249 := by
  apply prime_of_checked 607249 7 [2,2,2,2,3,3,4217] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 607249)^((607249-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 607249)^((607249-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4217 : (7 : ZMod 607249)^((607249-1)/4217)≠1 := power_ne_one [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_4217,h4217,True.intro⟩

theorem prime_10930483 : Nat.Prime 10930483 := by
  apply prime_of_checked 10930483 2 [2,3,3,607249] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10930483)^((10930483-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10930483)^((10930483-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h607249 : (2 : ZMod 10930483)^((10930483-1)/607249)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_607249,h607249,True.intro⟩

theorem prime_3000002225147 : Nat.Prime 3000002225147 := by
  apply prime_of_checked 3000002225147 2 [2,109,1259,10930483] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002225147)^((3000002225147-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 3000002225147)^((3000002225147-1)/109)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1259 : (2 : ZMod 3000002225147)^((3000002225147-1)/1259)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10930483 : (2 : ZMod 3000002225147)^((3000002225147-1)/10930483)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_109,h109,prime_1259,h1259,prime_10930483,h10930483,True.intro⟩

theorem prime_13751 : Nat.Prime 13751 := by
  apply prime_of_checked 13751 11 [2,5,5,5,5,11] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 13751)^((13751-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 13751)^((13751-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 13751)^((13751-1)/11)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_5,h5,prime_11,h11,True.intro⟩

theorem prime_14731 : Nat.Prime 14731 := by
  apply prime_of_checked 14731 10 [2,3,5,491] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 14731)^((14731-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 14731)^((14731-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 14731)^((14731-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (10 : ZMod 14731)^((14731-1)/491)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_491,h491,True.intro⟩

theorem prime_3000002178611 : Nat.Prime 3000002178611 := by
  apply prime_of_checked 3000002178611 2 [2,5,1481,13751,14731] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002178611)^((3000002178611-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000002178611)^((3000002178611-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (2 : ZMod 3000002178611)^((3000002178611-1)/1481)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13751 : (2 : ZMod 3000002178611)^((3000002178611-1)/13751)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14731 : (2 : ZMod 3000002178611)^((3000002178611-1)/14731)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_1481,h1481,prime_13751,h13751,prime_14731,h14731,True.intro⟩

theorem prime_4733 : Nat.Prime 4733 := by
  decide +kernel

theorem prime_905497 : Nat.Prime 905497 := by
  apply prime_of_checked 905497 7 [2,2,2,3,29,1301] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 905497)^((905497-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 905497)^((905497-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 905497)^((905497-1)/29)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1301 : (7 : ZMod 905497)^((905497-1)/1301)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_29,h29,prime_1301,h1301,True.intro⟩

theorem prime_63384791 : Nat.Prime 63384791 := by
  apply prime_of_checked 63384791 7 [2,5,7,905497] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 63384791)^((63384791-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 63384791)^((63384791-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 63384791)^((63384791-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h905497 : (7 : ZMod 63384791)^((63384791-1)/905497)≠1 := power_ne_one [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_905497,h905497,True.intro⟩

theorem prime_3000002158031 : Nat.Prime 3000002158031 := by
  apply prime_of_checked 3000002158031 7 [2,5,4733,63384791] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000002158031)^((3000002158031-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 3000002158031)^((3000002158031-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4733 : (7 : ZMod 3000002158031)^((3000002158031-1)/4733)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h63384791 : (7 : ZMod 3000002158031)^((3000002158031-1)/63384791)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_4733,h4733,prime_63384791,h63384791,True.intro⟩

theorem prime_6959 : Nat.Prime 6959 := by
  decide +kernel

theorem prime_3000002157989 : Nat.Prime 3000002157989 := by
  apply prime_of_checked 3000002157989 2 [2,2,11,1721,5693,6959] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000002157989)^((3000002157989-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3000002157989)^((3000002157989-1)/11)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1721 : (2 : ZMod 3000002157989)^((3000002157989-1)/1721)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5693 : (2 : ZMod 3000002157989)^((3000002157989-1)/5693)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6959 : (2 : ZMod 3000002157989)^((3000002157989-1)/6959)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_1721,h1721,prime_5693,h5693,prime_6959,h6959,True.intro⟩

theorem prime_214163 : Nat.Prime 214163 := by
  apply prime_of_checked 214163 5 [2,13,8237] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 214163)^((214163-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 214163)^((214163-1)/13)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8237 : (5 : ZMod 214163)^((214163-1)/8237)≠1 := power_ne_one [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_8237,h8237,True.intro⟩

theorem prime_6944449439 : Nat.Prime 6944449439 := by
  apply prime_of_checked 6944449439 7 [2,31,523,214163] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 6944449439)^((6944449439-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 6944449439)^((6944449439-1)/31)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h523 : (7 : ZMod 6944449439)^((6944449439-1)/523)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h214163 : (7 : ZMod 6944449439)^((6944449439-1)/214163)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_523,h523,prime_214163,h214163,True.intro⟩

theorem prime_166666786537 : Nat.Prime 166666786537 := by
  apply prime_of_checked 166666786537 5 [2,2,2,3,6944449439] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 166666786537)^((166666786537-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 166666786537)^((166666786537-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6944449439 : (5 : ZMod 166666786537)^((166666786537-1)/6944449439)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_6944449439,h6944449439,True.intro⟩

theorem prime_3000002157667 : Nat.Prime 3000002157667 := by
  apply prime_of_checked 3000002157667 3 [2,3,3,166666786537] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000002157667)^((3000002157667-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000002157667)^((3000002157667-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h166666786537 : (3 : ZMod 3000002157667)^((3000002157667-1)/166666786537)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_166666786537,h166666786537,True.intro⟩

theorem prime_9649 : Nat.Prime 9649 := by
  decide +kernel

theorem prime_617537 : Nat.Prime 617537 := by
  apply prime_of_checked 617537 3 [2,2,2,2,2,2,9649] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 617537)^((617537-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9649 : (3 : ZMod 617537)^((617537-1)/9649)≠1 := power_ne_one [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_9649,h9649,True.intro⟩

theorem prime_1500001078223 : Nat.Prime 1500001078223 := by
  apply prime_of_checked 1500001078223 5 [2,587,2069,617537] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1500001078223)^((1500001078223-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (5 : ZMod 1500001078223)^((1500001078223-1)/587)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2069 : (5 : ZMod 1500001078223)^((1500001078223-1)/2069)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h617537 : (5 : ZMod 1500001078223)^((1500001078223-1)/617537)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_587,h587,prime_2069,h2069,prime_617537,h617537,True.intro⟩

theorem prime_3000002156447 : Nat.Prime 3000002156447 := by
  apply prime_of_checked 3000002156447 5 [2,1500001078223] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000002156447)^((3000002156447-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1500001078223 : (5 : ZMod 3000002156447)^((3000002156447-1)/1500001078223)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1500001078223,h1500001078223,True.intro⟩

theorem prime_29819 : Nat.Prime 29819 := by
  apply prime_of_checked 29819 6 [2,17,877] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 29819)^((29819-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 29819)^((29819-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h877 : (6 : ZMod 29819)^((29819-1)/877)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_877,h877,True.intro⟩

theorem prime_300000132577 : Nat.Prime 300000132577 := by
  apply prime_of_checked 300000132577 5 [2,2,2,2,2,3,3,181,193,29819] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 300000132577)^((300000132577-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 300000132577)^((300000132577-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 300000132577)^((300000132577-1)/181)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (5 : ZMod 300000132577)^((300000132577-1)/193)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29819 : (5 : ZMod 300000132577)^((300000132577-1)/29819)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_181,h181,prime_193,h193,prime_29819,h29819,True.intro⟩

theorem prime_3000001325771 : Nat.Prime 3000001325771 := by
  apply prime_of_checked 3000001325771 2 [2,5,300000132577] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000001325771)^((3000001325771-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000001325771)^((3000001325771-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h300000132577 : (2 : ZMod 3000001325771)^((3000001325771-1)/300000132577)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_300000132577,h300000132577,True.intro⟩

end A154258.FourthWindowPrimes
