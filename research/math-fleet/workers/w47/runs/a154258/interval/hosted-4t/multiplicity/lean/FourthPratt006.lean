import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt003
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999998657949 : Nat.Prime 2999998657949 := by
  apply prime_of_checked 2999998657949 2 [2,2,61,12295076467] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999998657949)^((2999998657949-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2999998657949)^((2999998657949-1)/61)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12295076467 : (2 : ZMod 2999998657949)^((2999998657949-1)/12295076467)≠1 := power_ne_one [false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_61,h61,prime_12295076467,h12295076467,True.intro⟩

theorem prime_79 : Nat.Prime 79 := by
  decide +kernel

theorem prime_10903 : Nat.Prime 10903 := by
  apply prime_of_checked 10903 3 [2,3,23,79] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 10903)^((10903-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10903)^((10903-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 10903)^((10903-1)/23)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 10903)^((10903-1)/79)≠1 := power_ne_one [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_79,h79,True.intro⟩

theorem prime_65419 : Nat.Prime 65419 := by
  apply prime_of_checked 65419 3 [2,3,10903] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 65419)^((65419-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 65419)^((65419-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10903 : (3 : ZMod 65419)^((65419-1)/10903)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_10903,h10903,True.intro⟩

theorem prime_9013 : Nat.Prime 9013 := by
  decide +kernel

theorem prime_955379 : Nat.Prime 955379 := by
  apply prime_of_checked 955379 2 [2,53,9013] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 955379)^((955379-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 955379)^((955379-1)/53)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9013 : (2 : ZMod 955379)^((955379-1)/9013)≠1 := power_ne_one [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_53,h53,prime_9013,h9013,True.intro⟩

theorem prime_7643033 : Nat.Prime 7643033 := by
  apply prime_of_checked 7643033 3 [2,2,2,955379] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 7643033)^((7643033-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h955379 : (3 : ZMod 7643033)^((7643033-1)/955379)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_955379,h955379,True.intro⟩

theorem prime_2999997454963 : Nat.Prime 2999997454963 := by
  apply prime_of_checked 2999997454963 2 [2,3,65419,7643033] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999997454963)^((2999997454963-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999997454963)^((2999997454963-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h65419 : (2 : ZMod 2999997454963)^((2999997454963-1)/65419)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7643033 : (2 : ZMod 2999997454963)^((2999997454963-1)/7643033)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_65419,h65419,prime_7643033,h7643033,True.intro⟩

theorem prime_7883 : Nat.Prime 7883 := by
  decide +kernel

theorem prime_15121 : Nat.Prime 15121 := by
  apply prime_of_checked 15121 11 [2,2,2,2,3,3,3,5,7] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 15121)^((15121-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 15121)^((15121-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 15121)^((15121-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 15121)^((15121-1)/7)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,True.intro⟩

theorem prime_1499998240313 : Nat.Prime 1499998240313 := by
  apply prime_of_checked 1499998240313 5 [2,2,2,11,11,13,7883,15121] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1499998240313)^((1499998240313-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 1499998240313)^((1499998240313-1)/11)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1499998240313)^((1499998240313-1)/13)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7883 : (5 : ZMod 1499998240313)^((1499998240313-1)/7883)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15121 : (5 : ZMod 1499998240313)^((1499998240313-1)/15121)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_11,h11,prime_13,h13,prime_7883,h7883,prime_15121,h15121,True.intro⟩

theorem prime_2999996480627 : Nat.Prime 2999996480627 := by
  apply prime_of_checked 2999996480627 2 [2,1499998240313] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999996480627)^((2999996480627-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499998240313 : (2 : ZMod 2999996480627)^((2999996480627-1)/1499998240313)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499998240313,h1499998240313,True.intro⟩

theorem prime_109 : Nat.Prime 109 := by
  decide +kernel

theorem prime_811 : Nat.Prime 811 := by
  decide +kernel

theorem prime_2358485321 : Nat.Prime 2358485321 := by
  apply prime_of_checked 2358485321 3 [2,2,2,5,23,29,109,811] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2358485321)^((2358485321-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2358485321)^((2358485321-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 2358485321)^((2358485321-1)/23)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 2358485321)^((2358485321-1)/29)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 2358485321)^((2358485321-1)/109)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h811 : (3 : ZMod 2358485321)^((2358485321-1)/811)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_23,h23,prime_29,h29,prime_109,h109,prime_811,h811,True.intro⟩

theorem prime_2999993328313 : Nat.Prime 2999993328313 := by
  apply prime_of_checked 2999993328313 13 [2,2,2,3,53,2358485321] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999993328313)^((2999993328313-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999993328313)^((2999993328313-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (13 : ZMod 2999993328313)^((2999993328313-1)/53)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2358485321 : (13 : ZMod 2999993328313)^((2999993328313-1)/2358485321)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_53,h53,prime_2358485321,h2358485321,True.intro⟩

theorem prime_18251 : Nat.Prime 18251 := by
  apply prime_of_checked 18251 2 [2,5,5,5,73] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18251)^((18251-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 18251)^((18251-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 18251)^((18251-1)/73)≠1 := power_ne_one [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_73,h73,True.intro⟩

theorem prime_109507 : Nat.Prime 109507 := by
  apply prime_of_checked 109507 2 [2,3,18251] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 109507)^((109507-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 109507)^((109507-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18251 : (2 : ZMod 109507)^((109507-1)/18251)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_18251,h18251,True.intro⟩

theorem prime_127 : Nat.Prime 127 := by
  decide +kernel

theorem prime_1141477 : Nat.Prime 1141477 := by
  apply prime_of_checked 1141477 2 [2,2,3,7,107,127] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1141477)^((1141477-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1141477)^((1141477-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1141477)^((1141477-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 1141477)^((1141477-1)/107)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 1141477)^((1141477-1)/127)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_107,h107,prime_127,h127,True.intro⟩

theorem prime_2999993324137 : Nat.Prime 2999993324137 := by
  apply prime_of_checked 2999993324137 5 [2,2,2,3,109507,1141477] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999993324137)^((2999993324137-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999993324137)^((2999993324137-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109507 : (5 : ZMod 2999993324137)^((2999993324137-1)/109507)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1141477 : (5 : ZMod 2999993324137)^((2999993324137-1)/1141477)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_109507,h109507,prime_1141477,h1141477,True.intro⟩

theorem prime_1667 : Nat.Prime 1667 := by
  decide +kernel

theorem prime_40009 : Nat.Prime 40009 := by
  apply prime_of_checked 40009 11 [2,2,2,3,1667] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 40009)^((40009-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 40009)^((40009-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1667 : (11 : ZMod 40009)^((40009-1)/1667)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1667,h1667,True.intro⟩

theorem prime_880199 : Nat.Prime 880199 := by
  apply prime_of_checked 880199 13 [2,11,40009] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 880199)^((880199-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 880199)^((880199-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40009 : (13 : ZMod 880199)^((880199-1)/40009)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_40009,h40009,True.intro⟩

theorem prime_2999992814089 : Nat.Prime 2999992814089 := by
  apply prime_of_checked 2999992814089 7 [2,2,2,3,29,59,83,880199] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999992814089)^((2999992814089-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999992814089)^((2999992814089-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 2999992814089)^((2999992814089-1)/29)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 2999992814089)^((2999992814089-1)/59)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 2999992814089)^((2999992814089-1)/83)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h880199 : (7 : ZMod 2999992814089)^((2999992814089-1)/880199)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_29,h29,prime_59,h59,prime_83,h83,prime_880199,h880199,True.intro⟩

theorem prime_907 : Nat.Prime 907 := by
  decide +kernel

theorem prime_6133 : Nat.Prime 6133 := by
  decide +kernel

theorem prime_17977 : Nat.Prime 17977 := by
  apply prime_of_checked 17977 5 [2,2,2,3,7,107] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 17977)^((17977-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 17977)^((17977-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 17977)^((17977-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 17977)^((17977-1)/107)≠1 := power_ne_one [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_107,h107,True.intro⟩

theorem prime_2999982524611 : Nat.Prime 2999982524611 := by
  apply prime_of_checked 2999982524611 2 [2,3,5,907,6133,17977] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999982524611)^((2999982524611-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999982524611)^((2999982524611-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999982524611)^((2999982524611-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h907 : (2 : ZMod 2999982524611)^((2999982524611-1)/907)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6133 : (2 : ZMod 2999982524611)^((2999982524611-1)/6133)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17977 : (2 : ZMod 2999982524611)^((2999982524611-1)/17977)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_907,h907,prime_6133,h6133,prime_17977,h17977,True.intro⟩

theorem prime_461 : Nat.Prime 461 := by
  decide +kernel

theorem prime_227 : Nat.Prime 227 := by
  decide +kernel

theorem prime_238897 : Nat.Prime 238897 := by
  apply prime_of_checked 238897 5 [2,2,2,2,3,3,3,7,79] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 238897)^((238897-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 238897)^((238897-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 238897)^((238897-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 238897)^((238897-1)/79)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_79,h79,True.intro⟩

theorem prime_3253777141 : Nat.Prime 3253777141 := by
  apply prime_of_checked 3253777141 10 [2,2,3,5,227,238897] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 3253777141)^((3253777141-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 3253777141)^((3253777141-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 3253777141)^((3253777141-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (10 : ZMod 3253777141)^((3253777141-1)/227)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h238897 : (10 : ZMod 3253777141)^((3253777141-1)/238897)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_227,h227,prime_238897,h238897,True.intro⟩

theorem prime_2999982524003 : Nat.Prime 2999982524003 := by
  apply prime_of_checked 2999982524003 2 [2,461,3253777141] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999982524003)^((2999982524003-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h461 : (2 : ZMod 2999982524003)^((2999982524003-1)/461)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3253777141 : (2 : ZMod 2999982524003)^((2999982524003-1)/3253777141)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_461,h461,prime_3253777141,h3253777141,True.intro⟩

theorem prime_139 : Nat.Prime 139 := by
  decide +kernel

theorem prime_6367 : Nat.Prime 6367 := by
  decide +kernel

theorem prime_116821717 : Nat.Prime 116821717 := by
  apply prime_of_checked 116821717 5 [2,2,3,11,139,6367] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 116821717)^((116821717-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 116821717)^((116821717-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 116821717)^((116821717-1)/11)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 116821717)^((116821717-1)/139)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6367 : (5 : ZMod 116821717)^((116821717-1)/6367)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_139,h139,prime_6367,h6367,True.intro⟩

theorem prime_249998474381 : Nat.Prime 249998474381 := by
  apply prime_of_checked 249998474381 2 [2,2,5,107,116821717] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 249998474381)^((249998474381-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 249998474381)^((249998474381-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 249998474381)^((249998474381-1)/107)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h116821717 : (2 : ZMod 249998474381)^((249998474381-1)/116821717)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_107,h107,prime_116821717,h116821717,True.intro⟩

theorem prime_2999981692573 : Nat.Prime 2999981692573 := by
  apply prime_of_checked 2999981692573 2 [2,2,3,249998474381] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999981692573)^((2999981692573-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999981692573)^((2999981692573-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h249998474381 : (2 : ZMod 2999981692573)^((2999981692573-1)/249998474381)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_249998474381,h249998474381,True.intro⟩

theorem prime_4139 : Nat.Prime 4139 := by
  decide +kernel

theorem prime_49669 : Nat.Prime 49669 := by
  apply prime_of_checked 49669 2 [2,2,3,4139] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 49669)^((49669-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 49669)^((49669-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4139 : (2 : ZMod 49669)^((49669-1)/4139)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_4139,h4139,True.intro⟩

theorem prime_200265409 : Nat.Prime 200265409 := by
  apply prime_of_checked 200265409 13 [2,2,2,2,2,2,3,3,7,49669] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 200265409)^((200265409-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 200265409)^((200265409-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 200265409)^((200265409-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h49669 : (13 : ZMod 200265409)^((200265409-1)/49669)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_49669,h49669,True.intro⟩

end A154258.FourthWindowPrimes
