import KernelPratt
import FourthPratt001
import FourthPratt006
import FourthPratt012
import FourthPratt002
import FourthPratt045
import FourthPratt005
import FourthPratt030
import FourthPratt007
import FourthPratt021
import FourthPratt038
import FourthPratt035
import FourthPratt008
import FourthPratt004
import FourthPratt003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_8658961 : Nat.Prime 8658961 := by
  apply prime_of_checked 8658961 17 [2,2,2,2,3,5,109,331] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 8658961)^((8658961-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 8658961)^((8658961-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 8658961)^((8658961-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (17 : ZMod 8658961)^((8658961-1)/109)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (17 : ZMod 8658961)^((8658961-1)/331)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_109,h109,prime_331,h331,True.intro⟩

theorem prime_3000000945983 : Nat.Prime 3000000945983 := by
  apply prime_of_checked 3000000945983 5 [2,211,821,8658961] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000945983)^((3000000945983-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (5 : ZMod 3000000945983)^((3000000945983-1)/211)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h821 : (5 : ZMod 3000000945983)^((3000000945983-1)/821)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8658961 : (5 : ZMod 3000000945983)^((3000000945983-1)/8658961)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_211,h211,prime_821,h821,prime_8658961,h8658961,True.intro⟩

theorem prime_1999 : Nat.Prime 1999 := by
  decide +kernel

theorem prime_6003001 : Nat.Prime 6003001 := by
  apply prime_of_checked 6003001 17 [2,2,2,3,3,5,5,5,23,29] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 6003001)^((6003001-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 6003001)^((6003001-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 6003001)^((6003001-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (17 : ZMod 6003001)^((6003001-1)/23)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (17 : ZMod 6003001)^((6003001-1)/29)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_23,h23,prime_29,h29,True.intro⟩

theorem prime_2999999749751 : Nat.Prime 2999999749751 := by
  apply prime_of_checked 2999999749751 7 [2,5,5,5,1999,6003001] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999999749751)^((2999999749751-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2999999749751)^((2999999749751-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1999 : (7 : ZMod 2999999749751)^((2999999749751-1)/1999)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6003001 : (7 : ZMod 2999999749751)^((2999999749751-1)/6003001)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_1999,h1999,prime_6003001,h6003001,True.intro⟩

theorem prime_2699 : Nat.Prime 2699 := by
  decide +kernel

theorem prime_102563 : Nat.Prime 102563 := by
  apply prime_of_checked 102563 2 [2,19,2699] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 102563)^((102563-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 102563)^((102563-1)/19)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2699 : (2 : ZMod 102563)^((102563-1)/2699)≠1 := power_ne_one [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_2699,h2699,True.intro⟩

theorem prime_57692302879 : Nat.Prime 57692302879 := by
  apply prime_of_checked 57692302879 3 [2,3,7,59,227,102563] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 57692302879)^((57692302879-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 57692302879)^((57692302879-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 57692302879)^((57692302879-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 57692302879)^((57692302879-1)/59)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (3 : ZMod 57692302879)^((57692302879-1)/227)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h102563 : (3 : ZMod 57692302879)^((57692302879-1)/102563)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_59,h59,prime_227,h227,prime_102563,h102563,True.intro⟩

theorem prime_2999999749709 : Nat.Prime 2999999749709 := by
  apply prime_of_checked 2999999749709 2 [2,2,13,57692302879] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999749709)^((2999999749709-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999999749709)^((2999999749709-1)/13)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h57692302879 : (2 : ZMod 2999999749709)^((2999999749709-1)/57692302879)≠1 := power_ne_one [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_57692302879,h57692302879,True.intro⟩

theorem prime_6299 : Nat.Prime 6299 := by
  decide +kernel

theorem prime_56443 : Nat.Prime 56443 := by
  apply prime_of_checked 56443 5 [2,3,23,409] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 56443)^((56443-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 56443)^((56443-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 56443)^((56443-1)/23)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h409 : (5 : ZMod 56443)^((56443-1)/409)≠1 := power_ne_one [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_409,h409,True.intro⟩

theorem prime_2999999748167 : Nat.Prime 2999999748167 := by
  apply prime_of_checked 2999999748167 5 [2,4219,6299,56443] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999748167)^((2999999748167-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4219 : (5 : ZMod 2999999748167)^((2999999748167-1)/4219)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6299 : (5 : ZMod 2999999748167)^((2999999748167-1)/6299)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h56443 : (5 : ZMod 2999999748167)^((2999999748167-1)/56443)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_4219,h4219,prime_6299,h6299,prime_56443,h56443,True.intro⟩

theorem prime_2340937 : Nat.Prime 2340937 := by
  apply prime_of_checked 2340937 5 [2,2,2,3,3,13,41,61] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2340937)^((2340937-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2340937)^((2340937-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2340937)^((2340937-1)/13)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2340937)^((2340937-1)/41)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 2340937)^((2340937-1)/61)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_41,h41,prime_61,h61,True.intro⟩

theorem prime_2999999721107 : Nat.Prime 2999999721107 := by
  apply prime_of_checked 2999999721107 2 [2,79,8111,2340937] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999721107)^((2999999721107-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 2999999721107)^((2999999721107-1)/79)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8111 : (2 : ZMod 2999999721107)^((2999999721107-1)/8111)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2340937 : (2 : ZMod 2999999721107)^((2999999721107-1)/2340937)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_79,h79,prime_8111,h8111,prime_2340937,h2340937,True.intro⟩

theorem prime_17683 : Nat.Prime 17683 := by
  apply prime_of_checked 17683 5 [2,3,7,421] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 17683)^((17683-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 17683)^((17683-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 17683)^((17683-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (5 : ZMod 17683)^((17683-1)/421)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_421,h421,True.intro⟩

theorem prime_19183 : Nat.Prime 19183 := by
  apply prime_of_checked 19183 3 [2,3,23,139] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 19183)^((19183-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 19183)^((19183-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 19183)^((19183-1)/23)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 19183)^((19183-1)/139)≠1 := power_ne_one [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_139,h139,True.intro⟩

theorem prime_136363621579 : Nat.Prime 136363621579 := by
  apply prime_of_checked 136363621579 3 [2,3,67,17683,19183] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 136363621579)^((136363621579-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 136363621579)^((136363621579-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 136363621579)^((136363621579-1)/67)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17683 : (3 : ZMod 136363621579)^((136363621579-1)/17683)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19183 : (3 : ZMod 136363621579)^((136363621579-1)/19183)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_67,h67,prime_17683,h17683,prime_19183,h19183,True.intro⟩

theorem prime_2999999674739 : Nat.Prime 2999999674739 := by
  apply prime_of_checked 2999999674739 6 [2,11,136363621579] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999999674739)^((2999999674739-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 2999999674739)^((2999999674739-1)/11)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h136363621579 : (6 : ZMod 2999999674739)^((2999999674739-1)/136363621579)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_136363621579,h136363621579,True.intro⟩

theorem prime_2851 : Nat.Prime 2851 := by
  decide +kernel

theorem prime_2999994046877 : Nat.Prime 2999994046877 := by
  apply prime_of_checked 2999994046877 2 [2,2,109,293,2851,8237] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999994046877)^((2999994046877-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 2999994046877)^((2999994046877-1)/109)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 2999994046877)^((2999994046877-1)/293)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2851 : (2 : ZMod 2999994046877)^((2999994046877-1)/2851)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8237 : (2 : ZMod 2999994046877)^((2999994046877-1)/8237)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_109,h109,prime_293,h293,prime_2851,h2851,prime_8237,h8237,True.intro⟩

theorem prime_185993 : Nat.Prime 185993 := by
  apply prime_of_checked 185993 3 [2,2,2,67,347] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 185993)^((185993-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 185993)^((185993-1)/67)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (3 : ZMod 185993)^((185993-1)/347)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_67,h67,prime_347,h347,True.intro⟩

theorem prime_2999993064787 : Nat.Prime 2999993064787 := by
  apply prime_of_checked 2999993064787 2 [2,3,3,109,8221,185993] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999993064787)^((2999993064787-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999993064787)^((2999993064787-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 2999993064787)^((2999993064787-1)/109)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8221 : (2 : ZMod 2999993064787)^((2999993064787-1)/8221)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h185993 : (2 : ZMod 2999993064787)^((2999993064787-1)/185993)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_109,h109,prime_8221,h8221,prime_185993,h185993,True.intro⟩

theorem prime_994711 : Nat.Prime 994711 := by
  apply prime_of_checked 994711 3 [2,3,5,71,467] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 994711)^((994711-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 994711)^((994711-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 994711)^((994711-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 994711)^((994711-1)/71)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h467 : (3 : ZMod 994711)^((994711-1)/467)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_71,h71,prime_467,h467,True.intro⟩

theorem prime_101460523 : Nat.Prime 101460523 := by
  apply prime_of_checked 101460523 2 [2,3,17,994711] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 101460523)^((101460523-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 101460523)^((101460523-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 101460523)^((101460523-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h994711 : (2 : ZMod 101460523)^((101460523-1)/994711)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_994711,h994711,True.intro⟩

theorem prime_9740210209 : Nat.Prime 9740210209 := by
  apply prime_of_checked 9740210209 13 [2,2,2,2,2,3,101460523] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 9740210209)^((9740210209-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 9740210209)^((9740210209-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101460523 : (13 : ZMod 9740210209)^((9740210209-1)/101460523)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_101460523,h101460523,True.intro⟩

theorem prime_214284624599 : Nat.Prime 214284624599 := by
  apply prime_of_checked 214284624599 11 [2,11,9740210209] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 214284624599)^((214284624599-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 214284624599)^((214284624599-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9740210209 : (11 : ZMod 214284624599)^((214284624599-1)/9740210209)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_9740210209,h9740210209,True.intro⟩

theorem prime_2999984744387 : Nat.Prime 2999984744387 := by
  apply prime_of_checked 2999984744387 2 [2,7,214284624599] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999984744387)^((2999984744387-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999984744387)^((2999984744387-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h214284624599 : (2 : ZMod 2999984744387)^((2999984744387-1)/214284624599)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_214284624599,h214284624599,True.intro⟩

theorem prime_4957 : Nat.Prime 4957 := by
  decide +kernel

theorem prime_106213 : Nat.Prime 106213 := by
  apply prime_of_checked 106213 2 [2,2,3,53,167] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 106213)^((106213-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 106213)^((106213-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 106213)^((106213-1)/53)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 106213)^((106213-1)/167)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_53,h53,prime_167,h167,True.intro⟩

theorem prime_2999984698019 : Nat.Prime 2999984698019 := by
  apply prime_of_checked 2999984698019 2 [2,7,11,37,4957,106213] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999984698019)^((2999984698019-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999984698019)^((2999984698019-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2999984698019)^((2999984698019-1)/11)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2999984698019)^((2999984698019-1)/37)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4957 : (2 : ZMod 2999984698019)^((2999984698019-1)/4957)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h106213 : (2 : ZMod 2999984698019)^((2999984698019-1)/106213)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_11,h11,prime_37,h37,prime_4957,h4957,prime_106213,h106213,True.intro⟩

theorem prime_16607 : Nat.Prime 16607 := by
  apply prime_of_checked 16607 5 [2,19,19,23] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 16607)^((16607-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 16607)^((16607-1)/19)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 16607)^((16607-1)/23)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_19,h19,prime_23,h23,True.intro⟩

theorem prime_1826771 : Nat.Prime 1826771 := by
  apply prime_of_checked 1826771 2 [2,5,11,16607] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1826771)^((1826771-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1826771)^((1826771-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1826771)^((1826771-1)/11)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h16607 : (2 : ZMod 1826771)^((1826771-1)/16607)≠1 := power_ne_one [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_16607,h16607,True.intro⟩

end A154258.FourthWindowPrimes
