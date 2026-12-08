import KernelPratt
import FourthPratt001
import FourthPratt006
import FourthPratt017
import FourthPratt055
import FourthPratt036
import FourthPratt002
import FourthPratt053
import FourthPratt003
import FourthPratt009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_89599 : Nat.Prime 89599 := by
  apply prime_of_checked 89599 3 [2,3,109,137] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 89599)^((89599-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 89599)^((89599-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 89599)^((89599-1)/109)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 89599)^((89599-1)/137)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_109,h109,prime_137,h137,True.intro⟩

theorem prime_12780222163 : Nat.Prime 12780222163 := by
  apply prime_of_checked 12780222163 2 [2,3,23773,89599] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12780222163)^((12780222163-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12780222163)^((12780222163-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23773 : (2 : ZMod 12780222163)^((12780222163-1)/23773)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89599 : (2 : ZMod 12780222163)^((12780222163-1)/89599)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23773,h23773,prime_89599,h89599,True.intro⟩

theorem prime_1047978217367 : Nat.Prime 1047978217367 := by
  apply prime_of_checked 1047978217367 5 [2,41,12780222163] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1047978217367)^((1047978217367-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 1047978217367)^((1047978217367-1)/41)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12780222163 : (5 : ZMod 1047978217367)^((1047978217367-1)/12780222163)≠1 := power_ne_one [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41,h41,prime_12780222163,h12780222163,True.intro⟩

theorem prime_8429 : Nat.Prime 8429 := by
  decide +kernel

theorem prime_1536792139 : Nat.Prime 1536792139 := by
  apply prime_of_checked 1536792139 2 [2,3,3,7,1447,8429] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1536792139)^((1536792139-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1536792139)^((1536792139-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1536792139)^((1536792139-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1447 : (2 : ZMod 1536792139)^((1536792139-1)/1447)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8429 : (2 : ZMod 1536792139)^((1536792139-1)/8429)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_1447,h1447,prime_8429,h8429,True.intro⟩

theorem prime_596275349933 : Nat.Prime 596275349933 := by
  apply prime_of_checked 596275349933 2 [2,2,97,1536792139] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 596275349933)^((596275349933-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 596275349933)^((596275349933-1)/97)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1536792139 : (2 : ZMod 596275349933)^((596275349933-1)/1536792139)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_97,h97,prime_1536792139,h1536792139,True.intro⟩

theorem prime_287612641 : Nat.Prime 287612641 := by
  apply prime_of_checked 287612641 17 [2,2,2,2,2,3,3,3,5,7,9511] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 287612641)^((287612641-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 287612641)^((287612641-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 287612641)^((287612641-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 287612641)^((287612641-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9511 : (17 : ZMod 287612641)^((287612641-1)/9511)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_9511,h9511,True.intro⟩

theorem prime_495268967803 : Nat.Prime 495268967803 := by
  apply prime_of_checked 495268967803 2 [2,3,7,41,287612641] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 495268967803)^((495268967803-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 495268967803)^((495268967803-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 495268967803)^((495268967803-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 495268967803)^((495268967803-1)/41)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h287612641 : (2 : ZMod 495268967803)^((495268967803-1)/287612641)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_41,h41,prime_287612641,h287612641,True.intro⟩

theorem prime_15091 : Nat.Prime 15091 := by
  apply prime_of_checked 15091 2 [2,3,5,503] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 15091)^((15091-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15091)^((15091-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 15091)^((15091-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h503 : (2 : ZMod 15091)^((15091-1)/503)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_503,h503,True.intro⟩

theorem prime_9386603 : Nat.Prime 9386603 := by
  apply prime_of_checked 9386603 2 [2,311,15091] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 9386603)^((9386603-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 9386603)^((9386603-1)/311)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15091 : (2 : ZMod 9386603)^((9386603-1)/15091)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_311,h311,prime_15091,h15091,True.intro⟩

theorem prime_56319619 : Nat.Prime 56319619 := by
  apply prime_of_checked 56319619 2 [2,3,9386603] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 56319619)^((56319619-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 56319619)^((56319619-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9386603 : (2 : ZMod 56319619)^((56319619-1)/9386603)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_9386603,h9386603,True.intro⟩

theorem prime_489642767587 : Nat.Prime 489642767587 := by
  apply prime_of_checked 489642767587 2 [2,3,3,3,7,23,56319619] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 489642767587)^((489642767587-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 489642767587)^((489642767587-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 489642767587)^((489642767587-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 489642767587)^((489642767587-1)/23)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h56319619 : (2 : ZMod 489642767587)^((489642767587-1)/56319619)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_23,h23,prime_56319619,h56319619,True.intro⟩

end A154258.FourthWindowPrimes
