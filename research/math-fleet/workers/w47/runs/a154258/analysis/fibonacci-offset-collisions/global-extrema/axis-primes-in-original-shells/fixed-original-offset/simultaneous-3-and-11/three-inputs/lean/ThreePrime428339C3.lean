import Mathlib
import ThreePrime428339C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime1223 : Nat.Prime 1223 := by
  apply prime_of_checked 1223 5 [2,13,47] (by decide +kernel)
  · exact @power_one 1223 5 (1223-1) [false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1223)^((1223-1)/2) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/2) [true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1223)^((1223-1)/13) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/13) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 1223)^((1223-1)/47) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/47) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime47,h47,True.intro⟩

theorem prime1231 : Nat.Prime 1231 := by
  apply prime_of_checked 1231 3 [2,3,5,41] (by decide +kernel)
  · exact @power_one 1231 3 (1231-1) [false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1231)^((1231-1)/2) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/2) [true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1231)^((1231-1)/3) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/3) [false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1231)^((1231-1)/5) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/5) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 1231)^((1231-1)/41) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/41) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime41,h41,True.intro⟩

theorem prime1249 : Nat.Prime 1249 := by
  apply prime_of_checked 1249 7 [2,2,2,2,2,3,13] (by decide +kernel)
  · exact @power_one 1249 7 (1249-1) [false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1249)^((1249-1)/2) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/2) [false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1249)^((1249-1)/3) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/3) [false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 1249)^((1249-1)/13) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/13) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,True.intro⟩

theorem prime1321 : Nat.Prime 1321 := by
  apply prime_of_checked 1321 13 [2,2,2,3,5,11] (by decide +kernel)
  · exact @power_one 1321 13 (1321-1) [false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1321)^((1321-1)/2) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/2) [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 1321)^((1321-1)/3) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/3) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 1321)^((1321-1)/5) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/5) [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 1321)^((1321-1)/11) ≠ 1 :=
      @power_ne_one 1321 13 ((1321-1)/11) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime1381 : Nat.Prime 1381 := by
  apply prime_of_checked 1381 2 [2,2,3,5,23] (by decide +kernel)
  · exact @power_one 1381 2 (1381-1) [false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1381)^((1381-1)/2) ≠ 1 :=
      @power_ne_one 1381 2 ((1381-1)/2) [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1381)^((1381-1)/3) ≠ 1 :=
      @power_ne_one 1381 2 ((1381-1)/3) [false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1381)^((1381-1)/5) ≠ 1 :=
      @power_ne_one 1381 2 ((1381-1)/5) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1381)^((1381-1)/23) ≠ 1 :=
      @power_ne_one 1381 2 ((1381-1)/23) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime23,h23,True.intro⟩

theorem prime1427 : Nat.Prime 1427 := by
  apply prime_of_checked 1427 2 [2,23,31] (by decide +kernel)
  · exact @power_one 1427 2 (1427-1) [false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1427)^((1427-1)/2) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/2) [true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1427)^((1427-1)/23) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/23) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 1427)^((1427-1)/31) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/31) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime31,h31,True.intro⟩

theorem prime1433 : Nat.Prime 1433 := by
  apply prime_of_checked 1433 3 [2,2,2,179] (by decide +kernel)
  · exact @power_one 1433 3 (1433-1) [false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1433)^((1433-1)/2) ≠ 1 :=
      @power_ne_one 1433 3 ((1433-1)/2) [false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 1433)^((1433-1)/179) ≠ 1 :=
      @power_ne_one 1433 3 ((1433-1)/179) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime179,h179,True.intro⟩

theorem prime1471 : Nat.Prime 1471 := by
  apply prime_of_checked 1471 6 [2,3,5,7,7] (by decide +kernel)
  · exact @power_one 1471 6 (1471-1) [false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1471)^((1471-1)/2) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/2) [true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1471)^((1471-1)/3) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/3) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1471)^((1471-1)/5) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/5) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1471)^((1471-1)/7) ≠ 1 :=
      @power_ne_one 1471 6 ((1471-1)/7) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,True.intro⟩

theorem prime1511 : Nat.Prime 1511 := by
  apply prime_of_checked 1511 11 [2,5,151] (by decide +kernel)
  · exact @power_one 1511 11 (1511-1) [false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1511)^((1511-1)/2) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/2) [true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1511)^((1511-1)/5) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/5) [false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (11 : ZMod 1511)^((1511-1)/151) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/151) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime151,h151,True.intro⟩

theorem prime1553 : Nat.Prime 1553 := by
  apply prime_of_checked 1553 3 [2,2,2,2,97] (by decide +kernel)
  · exact @power_one 1553 3 (1553-1) [false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1553)^((1553-1)/2) ≠ 1 :=
      @power_ne_one 1553 3 ((1553-1)/2) [false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 1553)^((1553-1)/97) ≠ 1 :=
      @power_ne_one 1553 3 ((1553-1)/97) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime97,h97,True.intro⟩

theorem prime1559 : Nat.Prime 1559 := by
  apply prime_of_checked 1559 19 [2,19,41] (by decide +kernel)
  · exact @power_one 1559 19 (1559-1) [false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 1559)^((1559-1)/2) ≠ 1 :=
      @power_ne_one 1559 19 ((1559-1)/2) [true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (19 : ZMod 1559)^((1559-1)/19) ≠ 1 :=
      @power_ne_one 1559 19 ((1559-1)/19) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (19 : ZMod 1559)^((1559-1)/41) ≠ 1 :=
      @power_ne_one 1559 19 ((1559-1)/41) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime41,h41,True.intro⟩

theorem prime1583 : Nat.Prime 1583 := by
  apply prime_of_checked 1583 5 [2,7,113] (by decide +kernel)
  · exact @power_one 1583 5 (1583-1) [false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1583)^((1583-1)/2) ≠ 1 :=
      @power_ne_one 1583 5 ((1583-1)/2) [true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 1583)^((1583-1)/7) ≠ 1 :=
      @power_ne_one 1583 5 ((1583-1)/7) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 1583)^((1583-1)/113) ≠ 1 :=
      @power_ne_one 1583 5 ((1583-1)/113) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime113,h113,True.intro⟩

theorem prime1601 : Nat.Prime 1601 := by
  apply prime_of_checked 1601 3 [2,2,2,2,2,2,5,5] (by decide +kernel)
  · exact @power_one 1601 3 (1601-1) [false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1601)^((1601-1)/2) ≠ 1 :=
      @power_ne_one 1601 3 ((1601-1)/2) [false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1601)^((1601-1)/5) ≠ 1 :=
      @power_ne_one 1601 3 ((1601-1)/5) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,True.intro⟩

theorem prime1697 : Nat.Prime 1697 := by
  apply prime_of_checked 1697 3 [2,2,2,2,2,53] (by decide +kernel)
  · exact @power_one 1697 3 (1697-1) [false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1697)^((1697-1)/2) ≠ 1 :=
      @power_ne_one 1697 3 ((1697-1)/2) [false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 1697)^((1697-1)/53) ≠ 1 :=
      @power_ne_one 1697 3 ((1697-1)/53) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime53,h53,True.intro⟩

theorem prime1723 : Nat.Prime 1723 := by
  apply prime_of_checked 1723 3 [2,3,7,41] (by decide +kernel)
  · exact @power_one 1723 3 (1723-1) [false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1723)^((1723-1)/2) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/2) [true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1723)^((1723-1)/3) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/3) [false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1723)^((1723-1)/7) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/7) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 1723)^((1723-1)/41) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/41) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime41,h41,True.intro⟩

theorem prime1747 : Nat.Prime 1747 := by
  apply prime_of_checked 1747 2 [2,3,3,97] (by decide +kernel)
  · exact @power_one 1747 2 (1747-1) [false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1747)^((1747-1)/2) ≠ 1 :=
      @power_ne_one 1747 2 ((1747-1)/2) [true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1747)^((1747-1)/3) ≠ 1 :=
      @power_ne_one 1747 2 ((1747-1)/3) [false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 1747)^((1747-1)/97) ≠ 1 :=
      @power_ne_one 1747 2 ((1747-1)/97) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime97,h97,True.intro⟩

theorem prime1789 : Nat.Prime 1789 := by
  apply prime_of_checked 1789 6 [2,2,3,149] (by decide +kernel)
  · exact @power_one 1789 6 (1789-1) [false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1789)^((1789-1)/2) ≠ 1 :=
      @power_ne_one 1789 6 ((1789-1)/2) [false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1789)^((1789-1)/3) ≠ 1 :=
      @power_ne_one 1789 6 ((1789-1)/3) [false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (6 : ZMod 1789)^((1789-1)/149) ≠ 1 :=
      @power_ne_one 1789 6 ((1789-1)/149) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime149,h149,True.intro⟩

theorem prime1811 : Nat.Prime 1811 := by
  apply prime_of_checked 1811 6 [2,5,181] (by decide +kernel)
  · exact @power_one 1811 6 (1811-1) [false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1811)^((1811-1)/2) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/2) [true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1811)^((1811-1)/5) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/5) [false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (6 : ZMod 1811)^((1811-1)/181) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/181) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime181,h181,True.intro⟩

theorem prime1823 : Nat.Prime 1823 := by
  apply prime_of_checked 1823 5 [2,911] (by decide +kernel)
  · exact @power_one 1823 5 (1823-1) [false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1823)^((1823-1)/2) ≠ 1 :=
      @power_ne_one 1823 5 ((1823-1)/2) [true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h911 : (5 : ZMod 1823)^((1823-1)/911) ≠ 1 :=
      @power_ne_one 1823 5 ((1823-1)/911) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime911,h911,True.intro⟩

theorem prime1861 : Nat.Prime 1861 := by
  apply prime_of_checked 1861 2 [2,2,3,5,31] (by decide +kernel)
  · exact @power_one 1861 2 (1861-1) [false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1861)^((1861-1)/2) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/2) [false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1861)^((1861-1)/3) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/3) [false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1861)^((1861-1)/5) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/5) [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 1861)^((1861-1)/31) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/31) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime31,h31,True.intro⟩

theorem prime1877 : Nat.Prime 1877 := by
  apply prime_of_checked 1877 2 [2,2,7,67] (by decide +kernel)
  · exact @power_one 1877 2 (1877-1) [false,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1877)^((1877-1)/2) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/2) [false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1877)^((1877-1)/7) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/7) [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 1877)^((1877-1)/67) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/67) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime67,h67,True.intro⟩

theorem prime1889 : Nat.Prime 1889 := by
  apply prime_of_checked 1889 3 [2,2,2,2,2,59] (by decide +kernel)
  · exact @power_one 1889 3 (1889-1) [false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1889)^((1889-1)/2) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/2) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 1889)^((1889-1)/59) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/59) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime59,h59,True.intro⟩

theorem prime1993 : Nat.Prime 1993 := by
  apply prime_of_checked 1993 5 [2,2,2,3,83] (by decide +kernel)
  · exact @power_one 1993 5 (1993-1) [false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1993)^((1993-1)/2) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/2) [false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1993)^((1993-1)/3) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/3) [false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 1993)^((1993-1)/83) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/83) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime83,h83,True.intro⟩

theorem prime2011 : Nat.Prime 2011 := by
  apply prime_of_checked 2011 3 [2,3,5,67] (by decide +kernel)
  · exact @power_one 2011 3 (2011-1) [false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2011)^((2011-1)/2) ≠ 1 :=
      @power_ne_one 2011 3 ((2011-1)/2) [true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2011)^((2011-1)/3) ≠ 1 :=
      @power_ne_one 2011 3 ((2011-1)/3) [false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2011)^((2011-1)/5) ≠ 1 :=
      @power_ne_one 2011 3 ((2011-1)/5) [false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 2011)^((2011-1)/67) ≠ 1 :=
      @power_ne_one 2011 3 ((2011-1)/67) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime67,h67,True.intro⟩

theorem prime2137 : Nat.Prime 2137 := by
  apply prime_of_checked 2137 10 [2,2,2,3,89] (by decide +kernel)
  · exact @power_one 2137 10 (2137-1) [false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 2137)^((2137-1)/2) ≠ 1 :=
      @power_ne_one 2137 10 ((2137-1)/2) [false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2137)^((2137-1)/3) ≠ 1 :=
      @power_ne_one 2137 10 ((2137-1)/3) [false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (10 : ZMod 2137)^((2137-1)/89) ≠ 1 :=
      @power_ne_one 2137 10 ((2137-1)/89) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime89,h89,True.intro⟩

theorem prime2213 : Nat.Prime 2213 := by
  apply prime_of_checked 2213 2 [2,2,7,79] (by decide +kernel)
  · exact @power_one 2213 2 (2213-1) [false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2213)^((2213-1)/2) ≠ 1 :=
      @power_ne_one 2213 2 ((2213-1)/2) [false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2213)^((2213-1)/7) ≠ 1 :=
      @power_ne_one 2213 2 ((2213-1)/7) [false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 2213)^((2213-1)/79) ≠ 1 :=
      @power_ne_one 2213 2 ((2213-1)/79) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime79,h79,True.intro⟩

theorem prime2221 : Nat.Prime 2221 := by
  apply prime_of_checked 2221 2 [2,2,3,5,37] (by decide +kernel)
  · exact @power_one 2221 2 (2221-1) [false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2221)^((2221-1)/2) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/2) [false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2221)^((2221-1)/3) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/3) [false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2221)^((2221-1)/5) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/5) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2221)^((2221-1)/37) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/37) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime37,h37,True.intro⟩

theorem prime2377 : Nat.Prime 2377 := by
  apply prime_of_checked 2377 5 [2,2,2,3,3,3,11] (by decide +kernel)
  · exact @power_one 2377 5 (2377-1) [false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2377)^((2377-1)/2) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/2) [false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2377)^((2377-1)/3) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/3) [false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2377)^((2377-1)/11) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/11) [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime2441 : Nat.Prime 2441 := by
  apply prime_of_checked 2441 6 [2,2,2,5,61] (by decide +kernel)
  · exact @power_one 2441 6 (2441-1) [false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 2441)^((2441-1)/2) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/2) [false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2441)^((2441-1)/5) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/5) [false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 2441)^((2441-1)/61) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/61) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime61,h61,True.intro⟩

theorem prime2447 : Nat.Prime 2447 := by
  apply prime_of_checked 2447 5 [2,1223] (by decide +kernel)
  · exact @power_one 2447 5 (2447-1) [false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2447)^((2447-1)/2) ≠ 1 :=
      @power_ne_one 2447 5 ((2447-1)/2) [true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1223 : (5 : ZMod 2447)^((2447-1)/1223) ≠ 1 :=
      @power_ne_one 2447 5 ((2447-1)/1223) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1223,h1223,True.intro⟩

theorem prime2473 : Nat.Prime 2473 := by
  apply prime_of_checked 2473 5 [2,2,2,3,103] (by decide +kernel)
  · exact @power_one 2473 5 (2473-1) [false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2473)^((2473-1)/2) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/2) [false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2473)^((2473-1)/3) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/3) [false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 2473)^((2473-1)/103) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/103) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime103,h103,True.intro⟩

theorem prime2531 : Nat.Prime 2531 := by
  apply prime_of_checked 2531 2 [2,5,11,23] (by decide +kernel)
  · exact @power_one 2531 2 (2531-1) [false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2531)^((2531-1)/2) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/2) [true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2531)^((2531-1)/5) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/5) [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2531)^((2531-1)/11) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/11) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2531)^((2531-1)/23) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/23) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime23,h23,True.intro⟩

theorem prime2543 : Nat.Prime 2543 := by
  apply prime_of_checked 2543 5 [2,31,41] (by decide +kernel)
  · exact @power_one 2543 5 (2543-1) [false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2543)^((2543-1)/2) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/2) [true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 2543)^((2543-1)/31) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/31) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2543)^((2543-1)/41) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/41) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime41,h41,True.intro⟩

theorem prime2591 : Nat.Prime 2591 := by
  apply prime_of_checked 2591 7 [2,5,7,37] (by decide +kernel)
  · exact @power_one 2591 7 (2591-1) [false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2591)^((2591-1)/2) ≠ 1 :=
      @power_ne_one 2591 7 ((2591-1)/2) [true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2591)^((2591-1)/5) ≠ 1 :=
      @power_ne_one 2591 7 ((2591-1)/5) [false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 2591)^((2591-1)/7) ≠ 1 :=
      @power_ne_one 2591 7 ((2591-1)/7) [false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 2591)^((2591-1)/37) ≠ 1 :=
      @power_ne_one 2591 7 ((2591-1)/37) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime37,h37,True.intro⟩

theorem prime2677 : Nat.Prime 2677 := by
  apply prime_of_checked 2677 2 [2,2,3,223] (by decide +kernel)
  · exact @power_one 2677 2 (2677-1) [false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2677)^((2677-1)/2) ≠ 1 :=
      @power_ne_one 2677 2 ((2677-1)/2) [false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2677)^((2677-1)/3) ≠ 1 :=
      @power_ne_one 2677 2 ((2677-1)/3) [false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 2677)^((2677-1)/223) ≠ 1 :=
      @power_ne_one 2677 2 ((2677-1)/223) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime223,h223,True.intro⟩

theorem prime2711 : Nat.Prime 2711 := by
  apply prime_of_checked 2711 7 [2,5,271] (by decide +kernel)
  · exact @power_one 2711 7 (2711-1) [false,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2711)^((2711-1)/2) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/2) [true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2711)^((2711-1)/5) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/5) [false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (7 : ZMod 2711)^((2711-1)/271) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/271) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime271,h271,True.intro⟩

theorem prime2729 : Nat.Prime 2729 := by
  apply prime_of_checked 2729 3 [2,2,2,11,31] (by decide +kernel)
  · exact @power_one 2729 3 (2729-1) [false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2729)^((2729-1)/2) ≠ 1 :=
      @power_ne_one 2729 3 ((2729-1)/2) [false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2729)^((2729-1)/11) ≠ 1 :=
      @power_ne_one 2729 3 ((2729-1)/11) [false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2729)^((2729-1)/31) ≠ 1 :=
      @power_ne_one 2729 3 ((2729-1)/31) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime31,h31,True.intro⟩

theorem prime2731 : Nat.Prime 2731 := by
  apply prime_of_checked 2731 3 [2,3,5,7,13] (by decide +kernel)
  · exact @power_one 2731 3 (2731-1) [false,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2731)^((2731-1)/2) ≠ 1 :=
      @power_ne_one 2731 3 ((2731-1)/2) [true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2731)^((2731-1)/3) ≠ 1 :=
      @power_ne_one 2731 3 ((2731-1)/3) [false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2731)^((2731-1)/5) ≠ 1 :=
      @power_ne_one 2731 3 ((2731-1)/5) [false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2731)^((2731-1)/7) ≠ 1 :=
      @power_ne_one 2731 3 ((2731-1)/7) [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2731)^((2731-1)/13) ≠ 1 :=
      @power_ne_one 2731 3 ((2731-1)/13) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime13,h13,True.intro⟩

theorem prime2741 : Nat.Prime 2741 := by
  apply prime_of_checked 2741 2 [2,2,5,137] (by decide +kernel)
  · exact @power_one 2741 2 (2741-1) [false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2741)^((2741-1)/2) ≠ 1 :=
      @power_ne_one 2741 2 ((2741-1)/2) [false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2741)^((2741-1)/5) ≠ 1 :=
      @power_ne_one 2741 2 ((2741-1)/5) [false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 2741)^((2741-1)/137) ≠ 1 :=
      @power_ne_one 2741 2 ((2741-1)/137) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime137,h137,True.intro⟩

theorem prime3067 : Nat.Prime 3067 := by
  apply prime_of_checked 3067 2 [2,3,7,73] (by decide +kernel)
  · exact @power_one 3067 2 (3067-1) [false,true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3067)^((3067-1)/2) ≠ 1 :=
      @power_ne_one 3067 2 ((3067-1)/2) [true,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3067)^((3067-1)/3) ≠ 1 :=
      @power_ne_one 3067 2 ((3067-1)/3) [false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3067)^((3067-1)/7) ≠ 1 :=
      @power_ne_one 3067 2 ((3067-1)/7) [false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 3067)^((3067-1)/73) ≠ 1 :=
      @power_ne_one 3067 2 ((3067-1)/73) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime73,h73,True.intro⟩

end A154258.ThreePrime428339
