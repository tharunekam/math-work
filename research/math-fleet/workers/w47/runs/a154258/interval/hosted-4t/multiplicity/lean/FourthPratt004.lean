import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999999994403 : Nat.Prime 2999999994403 := by
  apply prime_of_checked 2999999994403 2 [2,3,17,17,283,491,12451] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999994403)^((2999999994403-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999994403)^((2999999994403-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2999999994403)^((2999999994403-1)/17)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (2 : ZMod 2999999994403)^((2999999994403-1)/283)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (2 : ZMod 2999999994403)^((2999999994403-1)/491)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12451 : (2 : ZMod 2999999994403)^((2999999994403-1)/12451)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_17,h17,prime_283,h283,prime_491,h491,prime_12451,h12451,True.intro⟩

theorem prime_2819 : Nat.Prime 2819 := by
  decide +kernel

theorem prime_1494071 : Nat.Prime 1494071 := by
  apply prime_of_checked 1494071 13 [2,5,53,2819] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 1494071)^((1494071-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 1494071)^((1494071-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (13 : ZMod 1494071)^((1494071-1)/53)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2819 : (13 : ZMod 1494071)^((1494071-1)/2819)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_53,h53,prime_2819,h2819,True.intro⟩

theorem prime_2988143 : Nat.Prime 2988143 := by
  apply prime_of_checked 2988143 5 [2,1494071] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2988143)^((2988143-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1494071 : (5 : ZMod 2988143)^((2988143-1)/1494071)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1494071,h1494071,True.intro⟩

theorem prime_71715433 : Nat.Prime 71715433 := by
  apply prime_of_checked 71715433 5 [2,2,2,3,2988143] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 71715433)^((71715433-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 71715433)^((71715433-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2988143 : (5 : ZMod 71715433)^((71715433-1)/2988143)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_2988143,h2988143,True.intro⟩

theorem prime_3012048187 : Nat.Prime 3012048187 := by
  apply prime_of_checked 3012048187 2 [2,3,7,71715433] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3012048187)^((3012048187-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3012048187)^((3012048187-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3012048187)^((3012048187-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71715433 : (2 : ZMod 3012048187)^((3012048187-1)/71715433)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_71715433,h71715433,True.intro⟩

theorem prime_499999999043 : Nat.Prime 499999999043 := by
  apply prime_of_checked 499999999043 2 [2,83,3012048187] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 499999999043)^((499999999043-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 499999999043)^((499999999043-1)/83)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3012048187 : (2 : ZMod 499999999043)^((499999999043-1)/3012048187)≠1 := power_ne_one [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_83,h83,prime_3012048187,h3012048187,True.intro⟩

theorem prime_2999999994259 : Nat.Prime 2999999994259 := by
  apply prime_of_checked 2999999994259 10 [2,3,499999999043] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2999999994259)^((2999999994259-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2999999994259)^((2999999994259-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499999999043 : (10 : ZMod 2999999994259)^((2999999994259-1)/499999999043)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_499999999043,h499999999043,True.intro⟩

theorem prime_71 : Nat.Prime 71 := by
  decide +kernel

theorem prime_6269 : Nat.Prime 6269 := by
  decide +kernel

theorem prime_12539 : Nat.Prime 12539 := by
  apply prime_of_checked 12539 2 [2,6269] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12539)^((12539-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6269 : (2 : ZMod 12539)^((12539-1)/6269)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6269,h6269,True.intro⟩

theorem prime_3343 : Nat.Prime 3343 := by
  decide +kernel

theorem prime_140407 : Nat.Prime 140407 := by
  apply prime_of_checked 140407 5 [2,3,7,3343] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 140407)^((140407-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 140407)^((140407-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 140407)^((140407-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3343 : (5 : ZMod 140407)^((140407-1)/3343)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_3343,h3343,True.intro⟩

theorem prime_499999997933 : Nat.Prime 499999997933 := by
  apply prime_of_checked 499999997933 2 [2,2,71,12539,140407] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 499999997933)^((499999997933-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 499999997933)^((499999997933-1)/71)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12539 : (2 : ZMod 499999997933)^((499999997933-1)/12539)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h140407 : (2 : ZMod 499999997933)^((499999997933-1)/140407)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_71,h71,prime_12539,h12539,prime_140407,h140407,True.intro⟩

theorem prime_2999999987599 : Nat.Prime 2999999987599 := by
  apply prime_of_checked 2999999987599 3 [2,3,499999997933] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999999987599)^((2999999987599-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999999987599)^((2999999987599-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499999997933 : (3 : ZMod 2999999987599)^((2999999987599-1)/499999997933)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_499999997933,h499999997933,True.intro⟩

theorem prime_1367 : Nat.Prime 1367 := by
  decide +kernel

theorem prime_9203 : Nat.Prime 9203 := by
  decide +kernel

theorem prime_883489 : Nat.Prime 883489 := by
  apply prime_of_checked 883489 7 [2,2,2,2,2,3,9203] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 883489)^((883489-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 883489)^((883489-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9203 : (7 : ZMod 883489)^((883489-1)/9203)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_9203,h9203,True.intro⟩

theorem prime_7246376779 : Nat.Prime 7246376779 := by
  apply prime_of_checked 7246376779 2 [2,3,1367,883489] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 7246376779)^((7246376779-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7246376779)^((7246376779-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1367 : (2 : ZMod 7246376779)^((7246376779-1)/1367)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h883489 : (2 : ZMod 7246376779)^((7246376779-1)/883489)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1367,h1367,prime_883489,h883489,True.intro⟩

theorem prime_2999999986507 : Nat.Prime 2999999986507 := by
  apply prime_of_checked 2999999986507 2 [2,3,3,23,7246376779] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999986507)^((2999999986507-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999986507)^((2999999986507-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999999986507)^((2999999986507-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7246376779 : (2 : ZMod 2999999986507)^((2999999986507-1)/7246376779)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_23,h23,prime_7246376779,h7246376779,True.intro⟩

theorem prime_487 : Nat.Prime 487 := by
  decide +kernel

theorem prime_32143 : Nat.Prime 32143 := by
  apply prime_of_checked 32143 6 [2,3,11,487] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 32143)^((32143-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 32143)^((32143-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 32143)^((32143-1)/11)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h487 : (6 : ZMod 32143)^((32143-1)/487)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_487,h487,True.intro⟩

theorem prime_514289 : Nat.Prime 514289 := by
  apply prime_of_checked 514289 3 [2,2,2,2,32143] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 514289)^((514289-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h32143 : (3 : ZMod 514289)^((514289-1)/32143)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_32143,h32143,True.intro⟩

theorem prime_166629637 : Nat.Prime 166629637 := by
  apply prime_of_checked 166629637 5 [2,2,3,3,3,3,514289] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 166629637)^((166629637-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 166629637)^((166629637-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h514289 : (5 : ZMod 166629637)^((166629637-1)/514289)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_514289,h514289,True.intro⟩

theorem prime_2999999984549 : Nat.Prime 2999999984549 := by
  apply prime_of_checked 2999999984549 2 [2,2,7,643,166629637] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999984549)^((2999999984549-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999999984549)^((2999999984549-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 2999999984549)^((2999999984549-1)/643)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h166629637 : (2 : ZMod 2999999984549)^((2999999984549-1)/166629637)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_643,h643,prime_166629637,h166629637,True.intro⟩

theorem prime_39667 : Nat.Prime 39667 := by
  apply prime_of_checked 39667 3 [2,3,11,601] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 39667)^((39667-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 39667)^((39667-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 39667)^((39667-1)/11)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h601 : (3 : ZMod 39667)^((39667-1)/601)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_601,h601,True.intro⟩

theorem prime_3517 : Nat.Prime 3517 := by
  decide +kernel

theorem prime_1575617 : Nat.Prime 1575617 := by
  apply prime_of_checked 1575617 3 [2,2,2,2,2,2,7,3517] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1575617)^((1575617-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1575617)^((1575617-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3517 : (3 : ZMod 1575617)^((1575617-1)/3517)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_3517,h3517,True.intro⟩

theorem prime_2999999977873 : Nat.Prime 2999999977873 := by
  apply prime_of_checked 2999999977873 5 [2,2,2,2,3,39667,1575617] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999977873)^((2999999977873-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999999977873)^((2999999977873-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h39667 : (5 : ZMod 2999999977873)^((2999999977873-1)/39667)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1575617 : (5 : ZMod 2999999977873)^((2999999977873-1)/1575617)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_39667,h39667,prime_1575617,h1575617,True.intro⟩

theorem prime_1223 : Nat.Prime 1223 := by
  decide +kernel

theorem prime_36691 : Nat.Prime 36691 := by
  apply prime_of_checked 36691 2 [2,3,5,1223] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 36691)^((36691-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 36691)^((36691-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 36691)^((36691-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1223 : (2 : ZMod 36691)^((36691-1)/1223)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1223,h1223,True.intro⟩

theorem prime_220147 : Nat.Prime 220147 := by
  apply prime_of_checked 220147 3 [2,3,36691] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 220147)^((220147-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 220147)^((220147-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36691 : (3 : ZMod 220147)^((220147-1)/36691)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_36691,h36691,True.intro⟩

theorem prime_241 : Nat.Prime 241 := by
  decide +kernel

theorem prime_89653 : Nat.Prime 89653 := by
  apply prime_of_checked 89653 17 [2,2,3,31,241] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 89653)^((89653-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 89653)^((89653-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 89653)^((89653-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (17 : ZMod 89653)^((89653-1)/241)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_31,h31,prime_241,h241,True.intro⟩

theorem prime_6813629 : Nat.Prime 6813629 := by
  apply prime_of_checked 6813629 2 [2,2,19,89653] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6813629)^((6813629-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 6813629)^((6813629-1)/19)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89653 : (2 : ZMod 6813629)^((6813629-1)/89653)≠1 := power_ne_one [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_89653,h89653,True.intro⟩

theorem prime_2999999966927 : Nat.Prime 2999999966927 := by
  apply prime_of_checked 2999999966927 5 [2,220147,6813629] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999999966927)^((2999999966927-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h220147 : (5 : ZMod 2999999966927)^((2999999966927-1)/220147)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6813629 : (5 : ZMod 2999999966927)^((2999999966927-1)/6813629)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_220147,h220147,prime_6813629,h6813629,True.intro⟩

theorem prime_683 : Nat.Prime 683 := by
  decide +kernel

theorem prime_61471 : Nat.Prime 61471 := by
  apply prime_of_checked 61471 3 [2,3,3,5,683] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 61471)^((61471-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 61471)^((61471-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 61471)^((61471-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h683 : (3 : ZMod 61471)^((61471-1)/683)≠1 := power_ne_one [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_683,h683,True.intro⟩

theorem prime_1319 : Nat.Prime 1319 := by
  decide +kernel

theorem prime_97607 : Nat.Prime 97607 := by
  apply prime_of_checked 97607 5 [2,37,1319] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 97607)^((97607-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 97607)^((97607-1)/37)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1319 : (5 : ZMod 97607)^((97607-1)/1319)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_1319,h1319,True.intro⟩

theorem prime_2999999948501 : Nat.Prime 2999999948501 := by
  apply prime_of_checked 2999999948501 2 [2,2,5,5,5,61471,97607] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999948501)^((2999999948501-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999999948501)^((2999999948501-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61471 : (2 : ZMod 2999999948501)^((2999999948501-1)/61471)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97607 : (2 : ZMod 2999999948501)^((2999999948501-1)/97607)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_61471,h61471,prime_97607,h97607,True.intro⟩

theorem prime_9817 : Nat.Prime 9817 := by
  decide +kernel

theorem prime_2713 : Nat.Prime 2713 := by
  decide +kernel

theorem prime_38199041 : Nat.Prime 38199041 := by
  apply prime_of_checked 38199041 3 [2,2,2,2,2,2,2,2,5,11,2713] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 38199041)^((38199041-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 38199041)^((38199041-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 38199041)^((38199041-1)/11)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2713 : (3 : ZMod 38199041)^((38199041-1)/2713)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_2713,h2713,True.intro⟩

theorem prime_2999999883977 : Nat.Prime 2999999883977 := by
  apply prime_of_checked 2999999883977 3 [2,2,2,9817,38199041] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999999883977)^((2999999883977-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h9817 : (3 : ZMod 2999999883977)^((2999999883977-1)/9817)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38199041 : (3 : ZMod 2999999883977)^((2999999883977-1)/38199041)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_9817,h9817,prime_38199041,h38199041,True.intro⟩

theorem prime_523 : Nat.Prime 523 := by
  decide +kernel

end A154258.FourthWindowPrimes
