import KernelPratt
import FourthPratt001
import FourthPratt054
import FourthPratt005
import FourthPratt006
import FourthPratt029
import FourthPratt009
import FourthPratt012
import FourthPratt017
import FourthPratt028
import FourthPratt023
import FourthPratt013
import FourthPratt002
import FourthPratt003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_259813 : Nat.Prime 259813 := by
  apply prime_of_checked 259813 6 [2,2,3,3,7,1031] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 259813)^((259813-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 259813)^((259813-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 259813)^((259813-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1031 : (6 : ZMod 259813)^((259813-1)/1031)≠1 := power_ne_one [false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_1031,h1031,True.intro⟩

theorem prime_435709 : Nat.Prime 435709 := by
  apply prime_of_checked 435709 10 [2,2,3,3,7,7,13,19] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 435709)^((435709-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 435709)^((435709-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 435709)^((435709-1)/7)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 435709)^((435709-1)/13)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 435709)^((435709-1)/19)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_7,h7,prime_13,h13,prime_19,h19,True.intro⟩

theorem prime_2037651523507 : Nat.Prime 2037651523507 := by
  apply prime_of_checked 2037651523507 3 [2,3,3,259813,435709] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2037651523507)^((2037651523507-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2037651523507)^((2037651523507-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h259813 : (3 : ZMod 2037651523507)^((2037651523507-1)/259813)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h435709 : (3 : ZMod 2037651523507)^((2037651523507-1)/435709)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_259813,h259813,prime_435709,h435709,True.intro⟩

theorem prime_59707 : Nat.Prime 59707 := by
  apply prime_of_checked 59707 3 [2,3,3,31,107] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 59707)^((59707-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 59707)^((59707-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 59707)^((59707-1)/31)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 59707)^((59707-1)/107)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_31,h31,prime_107,h107,True.intro⟩

theorem prime_1187562079811 : Nat.Prime 1187562079811 := by
  apply prime_of_checked 1187562079811 2 [2,5,17,79,1481,59707] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187562079811)^((1187562079811-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1187562079811)^((1187562079811-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1187562079811)^((1187562079811-1)/17)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 1187562079811)^((1187562079811-1)/79)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (2 : ZMod 1187562079811)^((1187562079811-1)/1481)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59707 : (2 : ZMod 1187562079811)^((1187562079811-1)/59707)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_17,h17,prime_79,h79,prime_1481,h1481,prime_59707,h59707,True.intro⟩

theorem prime_3209 : Nat.Prime 3209 := by
  decide +kernel

theorem prime_256721 : Nat.Prime 256721 := by
  apply prime_of_checked 256721 3 [2,2,2,2,5,3209] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 256721)^((256721-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 256721)^((256721-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3209 : (3 : ZMod 256721)^((256721-1)/3209)≠1 := power_ne_one [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_3209,h3209,True.intro⟩

theorem prime_5507 : Nat.Prime 5507 := by
  decide +kernel

theorem prime_770981 : Nat.Prime 770981 := by
  apply prime_of_checked 770981 2 [2,2,5,7,5507] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 770981)^((770981-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 770981)^((770981-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 770981)^((770981-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5507 : (2 : ZMod 770981)^((770981-1)/5507)≠1 := power_ne_one [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_5507,h5507,True.intro⟩

theorem prime_1187562079807 : Nat.Prime 1187562079807 := by
  apply prime_of_checked 1187562079807 3 [2,3,256721,770981] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1187562079807)^((1187562079807-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1187562079807)^((1187562079807-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h256721 : (3 : ZMod 1187562079807)^((1187562079807-1)/256721)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h770981 : (3 : ZMod 1187562079807)^((1187562079807-1)/770981)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_256721,h256721,prime_770981,h770981,True.intro⟩

theorem prime_38803 : Nat.Prime 38803 := by
  apply prime_of_checked 38803 5 [2,3,29,223] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 38803)^((38803-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 38803)^((38803-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 38803)^((38803-1)/29)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h223 : (5 : ZMod 38803)^((38803-1)/223)≠1 := power_ne_one [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_223,h223,True.intro⟩

theorem prime_3957907 : Nat.Prime 3957907 := by
  apply prime_of_checked 3957907 13 [2,3,17,38803] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3957907)^((3957907-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3957907)^((3957907-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 3957907)^((3957907-1)/17)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h38803 : (13 : ZMod 3957907)^((3957907-1)/38803)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_38803,h38803,True.intro⟩

theorem prime_28275287609 : Nat.Prime 28275287609 := by
  apply prime_of_checked 28275287609 3 [2,2,2,19,47,3957907] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 28275287609)^((28275287609-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 28275287609)^((28275287609-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 28275287609)^((28275287609-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3957907 : (3 : ZMod 28275287609)^((28275287609-1)/3957907)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_47,h47,prime_3957907,h3957907,True.intro⟩

theorem prime_1187562079579 : Nat.Prime 1187562079579 := by
  apply prime_of_checked 1187562079579 2 [2,3,7,28275287609] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187562079579)^((1187562079579-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1187562079579)^((1187562079579-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1187562079579)^((1187562079579-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h28275287609 : (2 : ZMod 1187562079579)^((1187562079579-1)/28275287609)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_28275287609,h28275287609,True.intro⟩

theorem prime_571969 : Nat.Prime 571969 := by
  apply prime_of_checked 571969 13 [2,2,2,2,2,2,3,3,3,331] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 571969)^((571969-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 571969)^((571969-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (13 : ZMod 571969)^((571969-1)/331)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_331,h331,True.intro⟩

theorem prime_1187562075631 : Nat.Prime 1187562075631 := by
  apply prime_of_checked 1187562075631 7 [2,3,5,7,9887,571969] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 1187562075631)^((1187562075631-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1187562075631)^((1187562075631-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1187562075631)^((1187562075631-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 1187562075631)^((1187562075631-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9887 : (7 : ZMod 1187562075631)^((1187562075631-1)/9887)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h571969 : (7 : ZMod 1187562075631)^((1187562075631-1)/571969)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_9887,h9887,prime_571969,h571969,True.intro⟩

theorem prime_743 : Nat.Prime 743 := by
  decide +kernel

theorem prime_126131 : Nat.Prime 126131 := by
  apply prime_of_checked 126131 2 [2,5,12613] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 126131)^((126131-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 126131)^((126131-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12613 : (2 : ZMod 126131)^((126131-1)/12613)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_12613,h12613,True.intro⟩

theorem prime_1009049 : Nat.Prime 1009049 := by
  apply prime_of_checked 1009049 3 [2,2,2,126131] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1009049)^((1009049-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h126131 : (3 : ZMod 1009049)^((1009049-1)/126131)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_126131,h126131,True.intro⟩

theorem prime_18162883 : Nat.Prime 18162883 := by
  apply prime_of_checked 18162883 2 [2,3,3,1009049] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18162883)^((18162883-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 18162883)^((18162883-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1009049 : (2 : ZMod 18162883)^((18162883-1)/1009049)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_1009049,h1009049,True.intro⟩

theorem prime_72651533 : Nat.Prime 72651533 := by
  apply prime_of_checked 72651533 2 [2,2,18162883] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 72651533)^((72651533-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18162883 : (2 : ZMod 72651533)^((72651533-1)/18162883)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_18162883,h18162883,True.intro⟩

theorem prime_1187561958419 : Nat.Prime 1187561958419 := by
  apply prime_of_checked 1187561958419 2 [2,11,743,72651533] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187561958419)^((1187561958419-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1187561958419)^((1187561958419-1)/11)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h743 : (2 : ZMod 1187561958419)^((1187561958419-1)/743)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h72651533 : (2 : ZMod 1187561958419)^((1187561958419-1)/72651533)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_743,h743,prime_72651533,h72651533,True.intro⟩

theorem prime_389 : Nat.Prime 389 := by
  decide +kernel

theorem prime_7477 : Nat.Prime 7477 := by
  decide +kernel

theorem prime_134587 : Nat.Prime 134587 := by
  apply prime_of_checked 134587 2 [2,3,3,7477] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 134587)^((134587-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 134587)^((134587-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7477 : (2 : ZMod 134587)^((134587-1)/7477)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7477,h7477,True.intro⟩

theorem prime_2827134523 : Nat.Prime 2827134523 := by
  apply prime_of_checked 2827134523 3 [2,3,3,3,389,134587] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2827134523)^((2827134523-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2827134523)^((2827134523-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h389 : (3 : ZMod 2827134523)^((2827134523-1)/389)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h134587 : (3 : ZMod 2827134523)^((2827134523-1)/134587)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_389,h389,prime_134587,h134587,True.intro⟩

theorem prime_118739649967 : Nat.Prime 118739649967 := by
  apply prime_of_checked 118739649967 6 [2,3,7,2827134523] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 118739649967)^((118739649967-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 118739649967)^((118739649967-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 118739649967)^((118739649967-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2827134523 : (6 : ZMod 118739649967)^((118739649967-1)/2827134523)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_2827134523,h2827134523,True.intro⟩

theorem prime_1187396499671 : Nat.Prime 1187396499671 := by
  apply prime_of_checked 1187396499671 7 [2,5,118739649967] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 1187396499671)^((1187396499671-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1187396499671)^((1187396499671-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h118739649967 : (7 : ZMod 1187396499671)^((1187396499671-1)/118739649967)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_118739649967,h118739649967,True.intro⟩

theorem prime_303367 : Nat.Prime 303367 := by
  apply prime_of_checked 303367 5 [2,3,7,31,233] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 303367)^((303367-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 303367)^((303367-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 303367)^((303367-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 303367)^((303367-1)/31)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (5 : ZMod 303367)^((303367-1)/233)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_31,h31,prime_233,h233,True.intro⟩

theorem prime_1213469 : Nat.Prime 1213469 := by
  apply prime_of_checked 1213469 2 [2,2,303367] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1213469)^((1213469-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h303367 : (2 : ZMod 1213469)^((1213469-1)/303367)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_303367,h303367,True.intro⟩

theorem prime_1184590864739 : Nat.Prime 1184590864739 := by
  apply prime_of_checked 1184590864739 2 [2,479,1019,1213469] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1184590864739)^((1184590864739-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h479 : (2 : ZMod 1184590864739)^((1184590864739-1)/479)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1019 : (2 : ZMod 1184590864739)^((1184590864739-1)/1019)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1213469 : (2 : ZMod 1184590864739)^((1184590864739-1)/1213469)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_479,h479,prime_1019,h1019,prime_1213469,h1213469,True.intro⟩

theorem prime_347989 : Nat.Prime 347989 := by
  apply prime_of_checked 347989 10 [2,2,3,47,617] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 347989)^((347989-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 347989)^((347989-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (10 : ZMod 347989)^((347989-1)/47)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h617 : (10 : ZMod 347989)^((347989-1)/617)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_47,h47,prime_617,h617,True.intro⟩

theorem prime_1688237 : Nat.Prime 1688237 := by
  apply prime_of_checked 1688237 2 [2,2,11,17,37,61] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1688237)^((1688237-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1688237)^((1688237-1)/11)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1688237)^((1688237-1)/17)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 1688237)^((1688237-1)/37)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 1688237)^((1688237-1)/61)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_17,h17,prime_37,h37,prime_61,h61,True.intro⟩

theorem prime_1174975810787 : Nat.Prime 1174975810787 := by
  apply prime_of_checked 1174975810787 2 [2,347989,1688237] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1174975810787)^((1174975810787-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h347989 : (2 : ZMod 1174975810787)^((1174975810787-1)/347989)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1688237 : (2 : ZMod 1174975810787)^((1174975810787-1)/1688237)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_347989,h347989,prime_1688237,h1688237,True.intro⟩

theorem prime_23773 : Nat.Prime 23773 := by
  apply prime_of_checked 23773 5 [2,2,3,7,283] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 23773)^((23773-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23773)^((23773-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 23773)^((23773-1)/7)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h283 : (5 : ZMod 23773)^((23773-1)/283)≠1 := power_ne_one [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_283,h283,True.intro⟩

end A154258.FourthWindowPrimes
