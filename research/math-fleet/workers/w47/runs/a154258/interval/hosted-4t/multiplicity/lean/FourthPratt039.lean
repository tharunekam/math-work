import KernelPratt
import FourthPratt001
import FourthPratt013
import FourthPratt012
import FourthPratt005
import FourthPratt010
import FourthPratt031
import FourthPratt034
import FourthPratt003
import FourthPratt008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_95041307 : Nat.Prime 95041307 := by
  apply prime_of_checked 95041307 2 [2,19,193,12959] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 95041307)^((95041307-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 95041307)^((95041307-1)/19)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h193 : (2 : ZMod 95041307)^((95041307-1)/193)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12959 : (2 : ZMod 95041307)^((95041307-1)/12959)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_193,h193,prime_12959,h12959,True.intro⟩

theorem prime_2851239211 : Nat.Prime 2851239211 := by
  apply prime_of_checked 2851239211 3 [2,3,5,95041307] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2851239211)^((2851239211-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2851239211)^((2851239211-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2851239211)^((2851239211-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h95041307 : (3 : ZMod 2851239211)^((2851239211-1)/95041307)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_95041307,h95041307,True.intro⟩

theorem prime_2959586301019 : Nat.Prime 2959586301019 := by
  apply prime_of_checked 2959586301019 3 [2,3,173,2851239211] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2959586301019)^((2959586301019-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2959586301019)^((2959586301019-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (3 : ZMod 2959586301019)^((2959586301019-1)/173)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2851239211 : (3 : ZMod 2959586301019)^((2959586301019-1)/2851239211)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_173,h173,prime_2851239211,h2851239211,True.intro⟩

theorem prime_733 : Nat.Prime 733 := by
  decide +kernel

theorem prime_24923 : Nat.Prime 24923 := by
  apply prime_of_checked 24923 2 [2,17,733] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 24923)^((24923-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 24923)^((24923-1)/17)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h733 : (2 : ZMod 24923)^((24923-1)/733)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_733,h733,True.intro⟩

theorem prime_369205483859 : Nat.Prime 369205483859 := by
  apply prime_of_checked 369205483859 2 [2,31,337,709,24923] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 369205483859)^((369205483859-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 369205483859)^((369205483859-1)/31)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 369205483859)^((369205483859-1)/337)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h709 : (2 : ZMod 369205483859)^((369205483859-1)/709)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h24923 : (2 : ZMod 369205483859)^((369205483859-1)/24923)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_337,h337,prime_709,h709,prime_24923,h24923,True.intro⟩

theorem prime_2953643870873 : Nat.Prime 2953643870873 := by
  apply prime_of_checked 2953643870873 3 [2,2,2,369205483859] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2953643870873)^((2953643870873-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h369205483859 : (3 : ZMod 2953643870873)^((2953643870873-1)/369205483859)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_369205483859,h369205483859,True.intro⟩

theorem prime_7643 : Nat.Prime 7643 := by
  decide +kernel

theorem prime_11112923 : Nat.Prime 11112923 := by
  apply prime_of_checked 11112923 2 [2,727,7643] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11112923)^((11112923-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h727 : (2 : ZMod 11112923)^((11112923-1)/727)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7643 : (2 : ZMod 11112923)^((11112923-1)/7643)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_727,h727,prime_7643,h7643,True.intro⟩

theorem prime_2948836343897 : Nat.Prime 2948836343897 := by
  apply prime_of_checked 2948836343897 3 [2,2,2,41,809,11112923] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2948836343897)^((2948836343897-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 2948836343897)^((2948836343897-1)/41)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h809 : (3 : ZMod 2948836343897)^((2948836343897-1)/809)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11112923 : (3 : ZMod 2948836343897)^((2948836343897-1)/11112923)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_41,h41,prime_809,h809,prime_11112923,h11112923,True.intro⟩

theorem prime_2213 : Nat.Prime 2213 := by
  decide +kernel

theorem prime_495713 : Nat.Prime 495713 := by
  apply prime_of_checked 495713 3 [2,2,2,2,2,7,2213] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 495713)^((495713-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 495713)^((495713-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2213 : (3 : ZMod 495713)^((495713-1)/2213)≠1 := power_ne_one [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_2213,h2213,True.intro⟩

theorem prime_991427 : Nat.Prime 991427 := by
  apply prime_of_checked 991427 2 [2,495713] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 991427)^((991427-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h495713 : (2 : ZMod 991427)^((991427-1)/495713)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_495713,h495713,True.intro⟩

theorem prime_951769921 : Nat.Prime 951769921 := by
  apply prime_of_checked 951769921 19 [2,2,2,2,2,2,3,5,991427] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 951769921)^((951769921-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 951769921)^((951769921-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 951769921)^((951769921-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h991427 : (19 : ZMod 951769921)^((951769921-1)/991427)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_991427,h991427,True.intro⟩

theorem prime_2946679675417 : Nat.Prime 2946679675417 := by
  apply prime_of_checked 2946679675417 5 [2,2,2,3,3,43,951769921] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2946679675417)^((2946679675417-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2946679675417)^((2946679675417-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 2946679675417)^((2946679675417-1)/43)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h951769921 : (5 : ZMod 2946679675417)^((2946679675417-1)/951769921)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_43,h43,prime_951769921,h951769921,True.intro⟩

theorem prime_2281 : Nat.Prime 2281 := by
  decide +kernel

theorem prime_46901923 : Nat.Prime 46901923 := by
  apply prime_of_checked 46901923 3 [2,3,23,149,2281] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 46901923)^((46901923-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 46901923)^((46901923-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 46901923)^((46901923-1)/23)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 46901923)^((46901923-1)/149)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2281 : (3 : ZMod 46901923)^((46901923-1)/2281)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_149,h149,prime_2281,h2281,True.intro⟩

theorem prime_2913735064453 : Nat.Prime 2913735064453 := by
  apply prime_of_checked 2913735064453 2 [2,2,3,31,167,46901923] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2913735064453)^((2913735064453-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2913735064453)^((2913735064453-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2913735064453)^((2913735064453-1)/31)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 2913735064453)^((2913735064453-1)/167)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h46901923 : (2 : ZMod 2913735064453)^((2913735064453-1)/46901923)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_31,h31,prime_167,h167,prime_46901923,h46901923,True.intro⟩

theorem prime_4877 : Nat.Prime 4877 := by
  decide +kernel

theorem prime_1487 : Nat.Prime 1487 := by
  decide +kernel

theorem prime_29741 : Nat.Prime 29741 := by
  apply prime_of_checked 29741 2 [2,2,5,1487] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 29741)^((29741-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 29741)^((29741-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1487 : (2 : ZMod 29741)^((29741-1)/1487)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_1487,h1487,True.intro⟩

theorem prime_178447 : Nat.Prime 178447 := by
  apply prime_of_checked 178447 3 [2,3,29741] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 178447)^((178447-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 178447)^((178447-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29741 : (3 : ZMod 178447)^((178447-1)/29741)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29741,h29741,True.intro⟩

theorem prime_2913717591613 : Nat.Prime 2913717591613 := by
  apply prime_of_checked 2913717591613 2 [2,2,3,3,3,31,4877,178447] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2913717591613)^((2913717591613-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2913717591613)^((2913717591613-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2913717591613)^((2913717591613-1)/31)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4877 : (2 : ZMod 2913717591613)^((2913717591613-1)/4877)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h178447 : (2 : ZMod 2913717591613)^((2913717591613-1)/178447)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_31,h31,prime_4877,h4877,prime_178447,h178447,True.intro⟩

theorem prime_1657 : Nat.Prime 1657 := by
  decide +kernel

theorem prime_1322287 : Nat.Prime 1322287 := by
  apply prime_of_checked 1322287 3 [2,3,7,19,1657] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1322287)^((1322287-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1322287)^((1322287-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1322287)^((1322287-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1322287)^((1322287-1)/19)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1657 : (3 : ZMod 1322287)^((1322287-1)/1657)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_19,h19,prime_1657,h1657,True.intro⟩

theorem prime_242785116071 : Nat.Prime 242785116071 := by
  apply prime_of_checked 242785116071 11 [2,5,7,43,61,1322287] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 242785116071)^((242785116071-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 242785116071)^((242785116071-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,false,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 242785116071)^((242785116071-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (11 : ZMod 242785116071)^((242785116071-1)/43)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (11 : ZMod 242785116071)^((242785116071-1)/61)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1322287 : (11 : ZMod 242785116071)^((242785116071-1)/1322287)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_43,h43,prime_61,h61,prime_1322287,h1322287,True.intro⟩

theorem prime_2913421392853 : Nat.Prime 2913421392853 := by
  apply prime_of_checked 2913421392853 6 [2,2,3,242785116071] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2913421392853)^((2913421392853-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2913421392853)^((2913421392853-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h242785116071 : (6 : ZMod 2913421392853)^((2913421392853-1)/242785116071)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_242785116071,h242785116071,True.intro⟩

theorem prime_169627 : Nat.Prime 169627 := by
  apply prime_of_checked 169627 2 [2,3,17,1663] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 169627)^((169627-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 169627)^((169627-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 169627)^((169627-1)/17)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1663 : (2 : ZMod 169627)^((169627-1)/1663)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_1663,h1663,True.intro⟩

theorem prime_1063 : Nat.Prime 1063 := by
  decide +kernel

theorem prime_357169 : Nat.Prime 357169 := by
  apply prime_of_checked 357169 13 [2,2,2,2,3,7,1063] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 357169)^((357169-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 357169)^((357169-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 357169)^((357169-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1063 : (13 : ZMod 357169)^((357169-1)/1063)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_1063,h1063,True.intro⟩

theorem prime_1428677 : Nat.Prime 1428677 := by
  apply prime_of_checked 1428677 2 [2,2,357169] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1428677)^((1428677-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h357169 : (2 : ZMod 1428677)^((1428677-1)/357169)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_357169,h357169,True.intro⟩

theorem prime_2908106321749 : Nat.Prime 2908106321749 := by
  apply prime_of_checked 2908106321749 6 [2,2,3,169627,1428677] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2908106321749)^((2908106321749-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2908106321749)^((2908106321749-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h169627 : (6 : ZMod 2908106321749)^((2908106321749-1)/169627)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1428677 : (6 : ZMod 2908106321749)^((2908106321749-1)/1428677)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_169627,h169627,prime_1428677,h1428677,True.intro⟩

theorem prime_2927 : Nat.Prime 2927 := by
  decide +kernel

theorem prime_12007 : Nat.Prime 12007 := by
  apply prime_of_checked 12007 13 [2,3,3,23,29] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 12007)^((12007-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 12007)^((12007-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 12007)^((12007-1)/23)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (13 : ZMod 12007)^((12007-1)/29)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_23,h23,prime_29,h29,True.intro⟩

theorem prime_421733869 : Nat.Prime 421733869 := by
  apply prime_of_checked 421733869 2 [2,2,3,2927,12007] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 421733869)^((421733869-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421733869)^((421733869-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2927 : (2 : ZMod 421733869)^((421733869-1)/2927)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12007 : (2 : ZMod 421733869)^((421733869-1)/12007)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_2927,h2927,prime_12007,h12007,True.intro⟩

theorem prime_2898998615507 : Nat.Prime 2898998615507 := by
  apply prime_of_checked 2898998615507 2 [2,7,491,421733869] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898998615507)^((2898998615507-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2898998615507)^((2898998615507-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (2 : ZMod 2898998615507)^((2898998615507-1)/491)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h421733869 : (2 : ZMod 2898998615507)^((2898998615507-1)/421733869)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_491,h491,prime_421733869,h421733869,True.intro⟩

theorem prime_1823 : Nat.Prime 1823 := by
  decide +kernel

theorem prime_113027 : Nat.Prime 113027 := by
  apply prime_of_checked 113027 2 [2,31,1823] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 113027)^((113027-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 113027)^((113027-1)/31)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1823 : (2 : ZMod 113027)^((113027-1)/1823)≠1 := power_ne_one [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_1823,h1823,True.intro⟩

end A154258.FourthWindowPrimes
