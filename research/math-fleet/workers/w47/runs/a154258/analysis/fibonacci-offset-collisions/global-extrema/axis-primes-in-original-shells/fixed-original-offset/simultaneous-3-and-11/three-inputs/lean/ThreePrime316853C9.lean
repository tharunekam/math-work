import Mathlib
import ThreePrime316853C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime2060523929 : Nat.Prime 2060523929 := by
  apply prime_of_checked 2060523929 3 [2,2,2,257565491] (by decide +kernel)
  · exact @power_one 2060523929 3 (2060523929-1) [false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2060523929)^((2060523929-1)/2) ≠ 1 :=
      @power_ne_one 2060523929 3 ((2060523929-1)/2) [false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h257565491 : (3 : ZMod 2060523929)^((2060523929-1)/257565491) ≠ 1 :=
      @power_ne_one 2060523929 3 ((2060523929-1)/257565491) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime257565491,h257565491,True.intro⟩

theorem prime2091575567 : Nat.Prime 2091575567 := by
  apply prime_of_checked 2091575567 5 [2,1045787783] (by decide +kernel)
  · exact @power_one 2091575567 5 (2091575567-1) [false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2091575567)^((2091575567-1)/2) ≠ 1 :=
      @power_ne_one 2091575567 5 ((2091575567-1)/2) [true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1045787783 : (5 : ZMod 2091575567)^((2091575567-1)/1045787783) ≠ 1 :=
      @power_ne_one 2091575567 5 ((2091575567-1)/1045787783) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1045787783,h1045787783,True.intro⟩

theorem prime2179913233 : Nat.Prime 2179913233 := by
  apply prime_of_checked 2179913233 17 [2,2,2,2,3,7,6487837] (by decide +kernel)
  · exact @power_one 2179913233 17 (2179913233-1) [false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 2179913233)^((2179913233-1)/2) ≠ 1 :=
      @power_ne_one 2179913233 17 ((2179913233-1)/2) [false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 2179913233)^((2179913233-1)/3) ≠ 1 :=
      @power_ne_one 2179913233 17 ((2179913233-1)/3) [false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 2179913233)^((2179913233-1)/7) ≠ 1 :=
      @power_ne_one 2179913233 17 ((2179913233-1)/7) [false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6487837 : (17 : ZMod 2179913233)^((2179913233-1)/6487837) ≠ 1 :=
      @power_ne_one 2179913233 17 ((2179913233-1)/6487837) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime6487837,h6487837,True.intro⟩

theorem prime3184751047 : Nat.Prime 3184751047 := by
  apply prime_of_checked 3184751047 3 [2,3,137,3874393] (by decide +kernel)
  · exact @power_one 3184751047 3 (3184751047-1) [false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3184751047)^((3184751047-1)/2) ≠ 1 :=
      @power_ne_one 3184751047 3 ((3184751047-1)/2) [true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3184751047)^((3184751047-1)/3) ≠ 1 :=
      @power_ne_one 3184751047 3 ((3184751047-1)/3) [false,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 3184751047)^((3184751047-1)/137) ≠ 1 :=
      @power_ne_one 3184751047 3 ((3184751047-1)/137) [false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3874393 : (3 : ZMod 3184751047)^((3184751047-1)/3874393) ≠ 1 :=
      @power_ne_one 3184751047 3 ((3184751047-1)/3874393) [false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime137,h137,prime3874393,h3874393,True.intro⟩

theorem prime4183012459 : Nat.Prime 4183012459 := by
  apply prime_of_checked 4183012459 2 [2,3,3,3373,68897] (by decide +kernel)
  · exact @power_one 4183012459 2 (4183012459-1) [false,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4183012459)^((4183012459-1)/2) ≠ 1 :=
      @power_ne_one 4183012459 2 ((4183012459-1)/2) [true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4183012459)^((4183012459-1)/3) ≠ 1 :=
      @power_ne_one 4183012459 2 ((4183012459-1)/3) [false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3373 : (2 : ZMod 4183012459)^((4183012459-1)/3373) ≠ 1 :=
      @power_ne_one 4183012459 2 ((4183012459-1)/3373) [false,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h68897 : (2 : ZMod 4183012459)^((4183012459-1)/68897) ≠ 1 :=
      @power_ne_one 4183012459 2 ((4183012459-1)/68897) [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3373,h3373,prime68897,h68897,True.intro⟩

theorem prime5001925783 : Nat.Prime 5001925783 := by
  apply prime_of_checked 5001925783 3 [2,3,7,7,7,23,105673] (by decide +kernel)
  · exact @power_one 5001925783 3 (5001925783-1) [false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5001925783)^((5001925783-1)/2) ≠ 1 :=
      @power_ne_one 5001925783 3 ((5001925783-1)/2) [true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5001925783)^((5001925783-1)/3) ≠ 1 :=
      @power_ne_one 5001925783 3 ((5001925783-1)/3) [false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 5001925783)^((5001925783-1)/7) ≠ 1 :=
      @power_ne_one 5001925783 3 ((5001925783-1)/7) [false,true,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 5001925783)^((5001925783-1)/23) ≠ 1 :=
      @power_ne_one 5001925783 3 ((5001925783-1)/23) [false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h105673 : (3 : ZMod 5001925783)^((5001925783-1)/105673) ≠ 1 :=
      @power_ne_one 5001925783 3 ((5001925783-1)/105673) [false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime7,h7,prime23,h23,prime105673,h105673,True.intro⟩

theorem prime8366237441 : Nat.Prime 8366237441 := by
  apply prime_of_checked 8366237441 3 [2,2,2,2,2,2,2,2,5,11,594193] (by decide +kernel)
  · exact @power_one 8366237441 3 (8366237441-1) [false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8366237441)^((8366237441-1)/2) ≠ 1 :=
      @power_ne_one 8366237441 3 ((8366237441-1)/2) [false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8366237441)^((8366237441-1)/5) ≠ 1 :=
      @power_ne_one 8366237441 3 ((8366237441-1)/5) [false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 8366237441)^((8366237441-1)/11) ≠ 1 :=
      @power_ne_one 8366237441 3 ((8366237441-1)/11) [false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h594193 : (3 : ZMod 8366237441)^((8366237441-1)/594193) ≠ 1 :=
      @power_ne_one 8366237441 3 ((8366237441-1)/594193) [false,false,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime594193,h594193,True.intro⟩

theorem prime9930668569 : Nat.Prime 9930668569 := by
  apply prime_of_checked 9930668569 7 [2,2,2,3,413777857] (by decide +kernel)
  · exact @power_one 9930668569 7 (9930668569-1) [false,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 9930668569)^((9930668569-1)/2) ≠ 1 :=
      @power_ne_one 9930668569 7 ((9930668569-1)/2) [false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 9930668569)^((9930668569-1)/3) ≠ 1 :=
      @power_ne_one 9930668569 7 ((9930668569-1)/3) [false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h413777857 : (7 : ZMod 9930668569)^((9930668569-1)/413777857) ≠ 1 :=
      @power_ne_one 9930668569 7 ((9930668569-1)/413777857) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime413777857,h413777857,True.intro⟩

theorem prime12549476531 : Nat.Prime 12549476531 := by
  apply prime_of_checked 12549476531 2 [2,5,29,239,181063] (by decide +kernel)
  · exact @power_one 12549476531 2 (12549476531-1) [false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12549476531)^((12549476531-1)/2) ≠ 1 :=
      @power_ne_one 12549476531 2 ((12549476531-1)/2) [true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12549476531)^((12549476531-1)/5) ≠ 1 :=
      @power_ne_one 12549476531 2 ((12549476531-1)/5) [false,true,false,true,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 12549476531)^((12549476531-1)/29) ≠ 1 :=
      @power_ne_one 12549476531 2 ((12549476531-1)/29) [false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 12549476531)^((12549476531-1)/239) ≠ 1 :=
      @power_ne_one 12549476531 2 ((12549476531-1)/239) [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181063 : (2 : ZMod 12549476531)^((12549476531-1)/181063) ≠ 1 :=
      @power_ne_one 12549476531 2 ((12549476531-1)/181063) [false,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime29,h29,prime239,h239,prime181063,h181063,True.intro⟩

theorem prime13814572843 : Nat.Prime 13814572843 := by
  apply prime_of_checked 13814572843 2 [2,3,3,3,3,3,7,7,31,18713] (by decide +kernel)
  · exact @power_one 13814572843 2 (13814572843-1) [false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13814572843)^((13814572843-1)/2) ≠ 1 :=
      @power_ne_one 13814572843 2 ((13814572843-1)/2) [true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 13814572843)^((13814572843-1)/3) ≠ 1 :=
      @power_ne_one 13814572843 2 ((13814572843-1)/3) [false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 13814572843)^((13814572843-1)/7) ≠ 1 :=
      @power_ne_one 13814572843 2 ((13814572843-1)/7) [false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 13814572843)^((13814572843-1)/31) ≠ 1 :=
      @power_ne_one 13814572843 2 ((13814572843-1)/31) [false,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18713 : (2 : ZMod 13814572843)^((13814572843-1)/18713) ≠ 1 :=
      @power_ne_one 13814572843 2 ((13814572843-1)/18713) [false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime31,h31,prime18713,h18713,True.intro⟩

theorem prime14110771603 : Nat.Prime 14110771603 := by
  apply prime_of_checked 14110771603 2 [2,3,71,33123877] (by decide +kernel)
  · exact @power_one 14110771603 2 (14110771603-1) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14110771603)^((14110771603-1)/2) ≠ 1 :=
      @power_ne_one 14110771603 2 ((14110771603-1)/2) [true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14110771603)^((14110771603-1)/3) ≠ 1 :=
      @power_ne_one 14110771603 2 ((14110771603-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 14110771603)^((14110771603-1)/71) ≠ 1 :=
      @power_ne_one 14110771603 2 ((14110771603-1)/71) [false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h33123877 : (2 : ZMod 14110771603)^((14110771603-1)/33123877) ≠ 1 :=
      @power_ne_one 14110771603 2 ((14110771603-1)/33123877) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime71,h71,prime33123877,h33123877,True.intro⟩

theorem prime14128110211 : Nat.Prime 14128110211 := by
  apply prime_of_checked 14128110211 2 [2,3,5,109,179,24137] (by decide +kernel)
  · exact @power_one 14128110211 2 (14128110211-1) [false,true,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14128110211)^((14128110211-1)/2) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/2) [true,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14128110211)^((14128110211-1)/3) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/3) [false,true,true,false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 14128110211)^((14128110211-1)/5) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/5) [false,true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 14128110211)^((14128110211-1)/109) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/109) [false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h179 : (2 : ZMod 14128110211)^((14128110211-1)/179) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/179) [false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h24137 : (2 : ZMod 14128110211)^((14128110211-1)/24137) ≠ 1 :=
      @power_ne_one 14128110211 2 ((14128110211-1)/24137) [false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime109,h109,prime179,h179,prime24137,h24137,True.intro⟩

theorem prime14128249339 : Nat.Prime 14128249339 := by
  apply prime_of_checked 14128249339 2 [2,3,3,3,7,1201,31121] (by decide +kernel)
  · exact @power_one 14128249339 2 (14128249339-1) [false,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14128249339)^((14128249339-1)/2) ≠ 1 :=
      @power_ne_one 14128249339 2 ((14128249339-1)/2) [true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14128249339)^((14128249339-1)/3) ≠ 1 :=
      @power_ne_one 14128249339 2 ((14128249339-1)/3) [false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 14128249339)^((14128249339-1)/7) ≠ 1 :=
      @power_ne_one 14128249339 2 ((14128249339-1)/7) [false,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1201 : (2 : ZMod 14128249339)^((14128249339-1)/1201) ≠ 1 :=
      @power_ne_one 14128249339 2 ((14128249339-1)/1201) [false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31121 : (2 : ZMod 14128249339)^((14128249339-1)/31121) ≠ 1 :=
      @power_ne_one 14128249339 2 ((14128249339-1)/31121) [false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime1201,h1201,prime31121,h31121,True.intro⟩

theorem prime14128252331 : Nat.Prime 14128252331 := by
  apply prime_of_checked 14128252331 2 [2,5,1412825233] (by decide +kernel)
  · exact @power_one 14128252331 2 (14128252331-1) [false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14128252331)^((14128252331-1)/2) ≠ 1 :=
      @power_ne_one 14128252331 2 ((14128252331-1)/2) [true,false,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 14128252331)^((14128252331-1)/5) ≠ 1 :=
      @power_ne_one 14128252331 2 ((14128252331-1)/5) [false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1412825233 : (2 : ZMod 14128252331)^((14128252331-1)/1412825233) ≠ 1 :=
      @power_ne_one 14128252331 2 ((14128252331-1)/1412825233) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1412825233,h1412825233,True.intro⟩

theorem prime15794512163 : Nat.Prime 15794512163 := by
  apply prime_of_checked 15794512163 5 [2,11,13,877,62971] (by decide +kernel)
  · exact @power_one 15794512163 5 (15794512163-1) [false,true,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15794512163)^((15794512163-1)/2) ≠ 1 :=
      @power_ne_one 15794512163 5 ((15794512163-1)/2) [true,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 15794512163)^((15794512163-1)/11) ≠ 1 :=
      @power_ne_one 15794512163 5 ((15794512163-1)/11) [false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 15794512163)^((15794512163-1)/13) ≠ 1 :=
      @power_ne_one 15794512163 5 ((15794512163-1)/13) [false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h877 : (5 : ZMod 15794512163)^((15794512163-1)/877) ≠ 1 :=
      @power_ne_one 15794512163 5 ((15794512163-1)/877) [false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h62971 : (5 : ZMod 15794512163)^((15794512163-1)/62971) ≠ 1 :=
      @power_ne_one 15794512163 5 ((15794512163-1)/62971) [false,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime13,h13,prime877,h877,prime62971,h62971,True.intro⟩

theorem prime16731524387 : Nat.Prime 16731524387 := by
  apply prime_of_checked 16731524387 2 [2,23,3923,92717] (by decide +kernel)
  · exact @power_one 16731524387 2 (16731524387-1) [false,true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 16731524387)^((16731524387-1)/2) ≠ 1 :=
      @power_ne_one 16731524387 2 ((16731524387-1)/2) [true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 16731524387)^((16731524387-1)/23) ≠ 1 :=
      @power_ne_one 16731524387 2 ((16731524387-1)/23) [false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3923 : (2 : ZMod 16731524387)^((16731524387-1)/3923) ≠ 1 :=
      @power_ne_one 16731524387 2 ((16731524387-1)/3923) [false,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h92717 : (2 : ZMod 16731524387)^((16731524387-1)/92717) ≠ 1 :=
      @power_ne_one 16731524387 2 ((16731524387-1)/92717) [false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime3923,h3923,prime92717,h92717,True.intro⟩

theorem prime16732474883 : Nat.Prime 16732474883 := by
  apply prime_of_checked 16732474883 2 [2,8366237441] (by decide +kernel)
  · exact @power_one 16732474883 2 (16732474883-1) [false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 16732474883)^((16732474883-1)/2) ≠ 1 :=
      @power_ne_one 16732474883 2 ((16732474883-1)/2) [true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8366237441 : (2 : ZMod 16732474883)^((16732474883-1)/8366237441) ≠ 1 :=
      @power_ne_one 16732474883 2 ((16732474883-1)/8366237441) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime8366237441,h8366237441,True.intro⟩

theorem prime44929541039 : Nat.Prime 44929541039 := by
  apply prime_of_checked 44929541039 11 [2,23,1009,968017] (by decide +kernel)
  · exact @power_one 44929541039 11 (44929541039-1) [false,true,true,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 44929541039)^((44929541039-1)/2) ≠ 1 :=
      @power_ne_one 44929541039 11 ((44929541039-1)/2) [true,true,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 44929541039)^((44929541039-1)/23) ≠ 1 :=
      @power_ne_one 44929541039 11 ((44929541039-1)/23) [false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (11 : ZMod 44929541039)^((44929541039-1)/1009) ≠ 1 :=
      @power_ne_one 44929541039 11 ((44929541039-1)/1009) [false,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h968017 : (11 : ZMod 44929541039)^((44929541039-1)/968017) ≠ 1 :=
      @power_ne_one 44929541039 11 ((44929541039-1)/968017) [false,true,true,true,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime1009,h1009,prime968017,h968017,True.intro⟩

theorem prime46959717523 : Nat.Prime 46959717523 := by
  apply prime_of_checked 46959717523 2 [2,3,43,47,3872647] (by decide +kernel)
  · exact @power_one 46959717523 2 (46959717523-1) [false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 46959717523)^((46959717523-1)/2) ≠ 1 :=
      @power_ne_one 46959717523 2 ((46959717523-1)/2) [true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 46959717523)^((46959717523-1)/3) ≠ 1 :=
      @power_ne_one 46959717523 2 ((46959717523-1)/3) [false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 46959717523)^((46959717523-1)/43) ≠ 1 :=
      @power_ne_one 46959717523 2 ((46959717523-1)/43) [false,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 46959717523)^((46959717523-1)/47) ≠ 1 :=
      @power_ne_one 46959717523 2 ((46959717523-1)/47) [false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3872647 : (2 : ZMod 46959717523)^((46959717523-1)/3872647) ≠ 1 :=
      @power_ne_one 46959717523 2 ((46959717523-1)/3872647) [false,true,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime43,h43,prime47,h47,prime3872647,h3872647,True.intro⟩

theorem prime47072855407 : Nat.Prime 47072855407 := by
  apply prime_of_checked 47072855407 3 [2,3,239,32826259] (by decide +kernel)
  · exact @power_one 47072855407 3 (47072855407-1) [false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 47072855407)^((47072855407-1)/2) ≠ 1 :=
      @power_ne_one 47072855407 3 ((47072855407-1)/2) [true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 47072855407)^((47072855407-1)/3) ≠ 1 :=
      @power_ne_one 47072855407 3 ((47072855407-1)/3) [false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (3 : ZMod 47072855407)^((47072855407-1)/239) ≠ 1 :=
      @power_ne_one 47072855407 3 ((47072855407-1)/239) [false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h32826259 : (3 : ZMod 47072855407)^((47072855407-1)/32826259) ≠ 1 :=
      @power_ne_one 47072855407 3 ((47072855407-1)/32826259) [false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime239,h239,prime32826259,h32826259,True.intro⟩

theorem prime47079531307 : Nat.Prime 47079531307 := by
  apply prime_of_checked 47079531307 2 [2,3,3,29,90190673] (by decide +kernel)
  · exact @power_one 47079531307 2 (47079531307-1) [false,true,false,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 47079531307)^((47079531307-1)/2) ≠ 1 :=
      @power_ne_one 47079531307 2 ((47079531307-1)/2) [true,false,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 47079531307)^((47079531307-1)/3) ≠ 1 :=
      @power_ne_one 47079531307 2 ((47079531307-1)/3) [false,true,true,true,false,false,false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 47079531307)^((47079531307-1)/29) ≠ 1 :=
      @power_ne_one 47079531307 2 ((47079531307-1)/29) [false,true,false,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h90190673 : (2 : ZMod 47079531307)^((47079531307-1)/90190673) ≠ 1 :=
      @power_ne_one 47079531307 2 ((47079531307-1)/90190673) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime29,h29,prime90190673,h90190673,True.intro⟩

theorem prime50190446549 : Nat.Prime 50190446549 := by
  apply prime_of_checked 50190446549 2 [2,2,11,97,11759711] (by decide +kernel)
  · exact @power_one 50190446549 2 (50190446549-1) [false,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 50190446549)^((50190446549-1)/2) ≠ 1 :=
      @power_ne_one 50190446549 2 ((50190446549-1)/2) [false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 50190446549)^((50190446549-1)/11) ≠ 1 :=
      @power_ne_one 50190446549 2 ((50190446549-1)/11) [false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 50190446549)^((50190446549-1)/97) ≠ 1 :=
      @power_ne_one 50190446549 2 ((50190446549-1)/97) [false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11759711 : (2 : ZMod 50190446549)^((50190446549-1)/11759711) ≠ 1 :=
      @power_ne_one 50190446549 2 ((50190446549-1)/11759711) [false,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime97,h97,prime11759711,h11759711,True.intro⟩

theorem prime50197861481 : Nat.Prime 50197861481 := by
  apply prime_of_checked 50197861481 3 [2,2,2,5,13,251,384599] (by decide +kernel)
  · exact @power_one 50197861481 3 (50197861481-1) [false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 50197861481)^((50197861481-1)/2) ≠ 1 :=
      @power_ne_one 50197861481 3 ((50197861481-1)/2) [false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 50197861481)^((50197861481-1)/5) ≠ 1 :=
      @power_ne_one 50197861481 3 ((50197861481-1)/5) [false,false,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 50197861481)^((50197861481-1)/13) ≠ 1 :=
      @power_ne_one 50197861481 3 ((50197861481-1)/13) [false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (3 : ZMod 50197861481)^((50197861481-1)/251) ≠ 1 :=
      @power_ne_one 50197861481 3 ((50197861481-1)/251) [false,false,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h384599 : (3 : ZMod 50197861481)^((50197861481-1)/384599) ≠ 1 :=
      @power_ne_one 50197861481 3 ((50197861481-1)/384599) [false,false,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime13,h13,prime251,h251,prime384599,h384599,True.intro⟩

theorem prime61650212747 : Nat.Prime 61650212747 := by
  apply prime_of_checked 61650212747 2 [2,101,101,3021773] (by decide +kernel)
  · exact @power_one 61650212747 2 (61650212747-1) [false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61650212747)^((61650212747-1)/2) ≠ 1 :=
      @power_ne_one 61650212747 2 ((61650212747-1)/2) [true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 61650212747)^((61650212747-1)/101) ≠ 1 :=
      @power_ne_one 61650212747 2 ((61650212747-1)/101) [false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3021773 : (2 : ZMod 61650212747)^((61650212747-1)/3021773) ≠ 1 :=
      @power_ne_one 61650212747 2 ((61650212747-1)/3021773) [false,true,false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime101,h101,prime101,h101,prime3021773,h3021773,True.intro⟩

theorem prime61814446643 : Nat.Prime 61814446643 := by
  apply prime_of_checked 61814446643 2 [2,13,53,149,163,1847] (by decide +kernel)
  · exact @power_one 61814446643 2 (61814446643-1) [false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61814446643)^((61814446643-1)/2) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/2) [true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 61814446643)^((61814446643-1)/13) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/13) [false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 61814446643)^((61814446643-1)/53) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/53) [false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 61814446643)^((61814446643-1)/149) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/149) [false,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 61814446643)^((61814446643-1)/163) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/163) [false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1847 : (2 : ZMod 61814446643)^((61814446643-1)/1847) ≠ 1 :=
      @power_ne_one 61814446643 2 ((61814446643-1)/1847) [false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime53,h53,prime149,h149,prime163,h163,prime1847,h1847,True.intro⟩

theorem prime61815717871 : Nat.Prime 61815717871 := by
  apply prime_of_checked 61815717871 12 [2,3,5,2060523929] (by decide +kernel)
  · exact @power_one 61815717871 12 (61815717871-1) [false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 61815717871)^((61815717871-1)/2) ≠ 1 :=
      @power_ne_one 61815717871 12 ((61815717871-1)/2) [true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 61815717871)^((61815717871-1)/3) ≠ 1 :=
      @power_ne_one 61815717871 12 ((61815717871-1)/3) [false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 61815717871)^((61815717871-1)/5) ≠ 1 :=
      @power_ne_one 61815717871 12 ((61815717871-1)/5) [false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2060523929 : (12 : ZMod 61815717871)^((61815717871-1)/2060523929) ≠ 1 :=
      @power_ne_one 61815717871 12 ((61815717871-1)/2060523929) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime2060523929,h2060523929,True.intro⟩

theorem prime61815764239 : Nat.Prime 61815764239 := by
  apply prime_of_checked 61815764239 6 [2,3,1039,9915907] (by decide +kernel)
  · exact @power_one 61815764239 6 (61815764239-1) [false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 61815764239)^((61815764239-1)/2) ≠ 1 :=
      @power_ne_one 61815764239 6 ((61815764239-1)/2) [true,true,true,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 61815764239)^((61815764239-1)/3) ≠ 1 :=
      @power_ne_one 61815764239 6 ((61815764239-1)/3) [false,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1039 : (6 : ZMod 61815764239)^((61815764239-1)/1039) ≠ 1 :=
      @power_ne_one 61815764239 6 ((61815764239-1)/1039) [false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9915907 : (6 : ZMod 61815764239)^((61815764239-1)/9915907) ≠ 1 :=
      @power_ne_one 61815764239 6 ((61815764239-1)/9915907) [false,true,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1039,h1039,prime9915907,h9915907,True.intro⟩

theorem prime61815788707 : Nat.Prime 61815788707 := by
  apply prime_of_checked 61815788707 20 [2,3,7,1471804493] (by decide +kernel)
  · exact @power_one 61815788707 20 (61815788707-1) [false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (20 : ZMod 61815788707)^((61815788707-1)/2) ≠ 1 :=
      @power_ne_one 61815788707 20 ((61815788707-1)/2) [true,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (20 : ZMod 61815788707)^((61815788707-1)/3) ≠ 1 :=
      @power_ne_one 61815788707 20 ((61815788707-1)/3) [false,true,true,false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (20 : ZMod 61815788707)^((61815788707-1)/7) ≠ 1 :=
      @power_ne_one 61815788707 20 ((61815788707-1)/7) [false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1471804493 : (20 : ZMod 61815788707)^((61815788707-1)/1471804493) ≠ 1 :=
      @power_ne_one 61815788707 20 ((61815788707-1)/1471804493) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime1471804493,h1471804493,True.intro⟩

theorem prime61815791299 : Nat.Prime 61815791299 := by
  apply prime_of_checked 61815791299 2 [2,3,5519,1866757] (by decide +kernel)
  · exact @power_one 61815791299 2 (61815791299-1) [false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61815791299)^((61815791299-1)/2) ≠ 1 :=
      @power_ne_one 61815791299 2 ((61815791299-1)/2) [true,false,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 61815791299)^((61815791299-1)/3) ≠ 1 :=
      @power_ne_one 61815791299 2 ((61815791299-1)/3) [false,true,true,false,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5519 : (2 : ZMod 61815791299)^((61815791299-1)/5519) ≠ 1 :=
      @power_ne_one 61815791299 2 ((61815791299-1)/5519) [false,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1866757 : (2 : ZMod 61815791299)^((61815791299-1)/1866757) ≠ 1 :=
      @power_ne_one 61815791299 2 ((61815791299-1)/1866757) [false,true,false,true,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5519,h5519,prime1866757,h1866757,True.intro⟩

theorem prime61815792679 : Nat.Prime 61815792679 := by
  apply prime_of_checked 61815792679 3 [2,3,5387,1912499] (by decide +kernel)
  · exact @power_one 61815792679 3 (61815792679-1) [false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 61815792679)^((61815792679-1)/2) ≠ 1 :=
      @power_ne_one 61815792679 3 ((61815792679-1)/2) [true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 61815792679)^((61815792679-1)/3) ≠ 1 :=
      @power_ne_one 61815792679 3 ((61815792679-1)/3) [false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5387 : (3 : ZMod 61815792679)^((61815792679-1)/5387) ≠ 1 :=
      @power_ne_one 61815792679 3 ((61815792679-1)/5387) [false,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1912499 : (3 : ZMod 61815792679)^((61815792679-1)/1912499) ≠ 1 :=
      @power_ne_one 61815792679 3 ((61815792679-1)/1912499) [false,true,false,false,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5387,h5387,prime1912499,h1912499,True.intro⟩

theorem prime79985047313 : Nat.Prime 79985047313 := by
  apply prime_of_checked 79985047313 3 [2,2,2,2,59,84729923] (by decide +kernel)
  · exact @power_one 79985047313 3 (79985047313-1) [false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 79985047313)^((79985047313-1)/2) ≠ 1 :=
      @power_ne_one 79985047313 3 ((79985047313-1)/2) [false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 79985047313)^((79985047313-1)/59) ≠ 1 :=
      @power_ne_one 79985047313 3 ((79985047313-1)/59) [false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h84729923 : (3 : ZMod 79985047313)^((79985047313-1)/84729923) ≠ 1 :=
      @power_ne_one 79985047313 3 ((79985047313-1)/84729923) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime59,h59,prime84729923,h84729923,True.intro⟩

theorem prime80013331777 : Nat.Prime 80013331777 := by
  apply prime_of_checked 80013331777 10 [2,2,2,2,2,2,3,7,23,109,23747] (by decide +kernel)
  · exact @power_one 80013331777 10 (80013331777-1) [false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 80013331777)^((80013331777-1)/2) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/2) [false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 80013331777)^((80013331777-1)/3) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/3) [false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 80013331777)^((80013331777-1)/7) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/7) [false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 80013331777)^((80013331777-1)/23) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/23) [false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (10 : ZMod 80013331777)^((80013331777-1)/109) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/109) [false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23747 : (10 : ZMod 80013331777)^((80013331777-1)/23747) ≠ 1 :=
      @power_ne_one 80013331777 10 ((80013331777-1)/23747) [false,false,false,false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime109,h109,prime23747,h23747,True.intro⟩

theorem prime80030670409 : Nat.Prime 80030670409 := by
  apply prime_of_checked 80030670409 17 [2,2,2,3,3,3,3,13,9500317] (by decide +kernel)
  · exact @power_one 80030670409 17 (80030670409-1) [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 80030670409)^((80030670409-1)/2) ≠ 1 :=
      @power_ne_one 80030670409 17 ((80030670409-1)/2) [false,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 80030670409)^((80030670409-1)/3) ≠ 1 :=
      @power_ne_one 80030670409 17 ((80030670409-1)/3) [false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 80030670409)^((80030670409-1)/13) ≠ 1 :=
      @power_ne_one 80030670409 17 ((80030670409-1)/13) [false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h9500317 : (17 : ZMod 80030670409)^((80030670409-1)/9500317) ≠ 1 :=
      @power_ne_one 80030670409 17 ((80030670409-1)/9500317) [false,false,false,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime13,h13,prime9500317,h9500317,True.intro⟩

theorem prime80030812097 : Nat.Prime 80030812097 := by
  apply prime_of_checked 80030812097 3 [2,2,2,2,2,2,727,1720057] (by decide +kernel)
  · exact @power_one 80030812097 3 (80030812097-1) [false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 80030812097)^((80030812097-1)/2) ≠ 1 :=
      @power_ne_one 80030812097 3 ((80030812097-1)/2) [false,false,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h727 : (3 : ZMod 80030812097)^((80030812097-1)/727) ≠ 1 :=
      @power_ne_one 80030812097 3 ((80030812097-1)/727) [false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1720057 : (3 : ZMod 80030812097)^((80030812097-1)/1720057) ≠ 1 :=
      @power_ne_one 80030812097 3 ((80030812097-1)/1720057) [false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime727,h727,prime1720057,h1720057,True.intro⟩

theorem prime80030812529 : Nat.Prime 80030812529 := by
  apply prime_of_checked 80030812529 3 [2,2,2,2,5001925783] (by decide +kernel)
  · exact @power_one 80030812529 3 (80030812529-1) [false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 80030812529)^((80030812529-1)/2) ≠ 1 :=
      @power_ne_one 80030812529 3 ((80030812529-1)/2) [false,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5001925783 : (3 : ZMod 80030812529)^((80030812529-1)/5001925783) ≠ 1 :=
      @power_ne_one 80030812529 3 ((80030812529-1)/5001925783) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5001925783,h5001925783,True.intro⟩

theorem prime85596317201 : Nat.Prime 85596317201 := by
  apply prime_of_checked 85596317201 6 [2,2,2,2,5,5,173,257,4813] (by decide +kernel)
  · exact @power_one 85596317201 6 (85596317201-1) [false,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 85596317201)^((85596317201-1)/2) ≠ 1 :=
      @power_ne_one 85596317201 6 ((85596317201-1)/2) [false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 85596317201)^((85596317201-1)/5) ≠ 1 :=
      @power_ne_one 85596317201 6 ((85596317201-1)/5) [false,false,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (6 : ZMod 85596317201)^((85596317201-1)/173) ≠ 1 :=
      @power_ne_one 85596317201 6 ((85596317201-1)/173) [false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (6 : ZMod 85596317201)^((85596317201-1)/257) ≠ 1 :=
      @power_ne_one 85596317201 6 ((85596317201-1)/257) [false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4813 : (6 : ZMod 85596317201)^((85596317201-1)/4813) ≠ 1 :=
      @power_ne_one 85596317201 6 ((85596317201-1)/4813) [false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime173,h173,prime257,h257,prime4813,h4813,True.intro⟩

theorem prime85644632819 : Nat.Prime 85644632819 := by
  apply prime_of_checked 85644632819 2 [2,83,515931523] (by decide +kernel)
  · exact @power_one 85644632819 2 (85644632819-1) [false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 85644632819)^((85644632819-1)/2) ≠ 1 :=
      @power_ne_one 85644632819 2 ((85644632819-1)/2) [true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 85644632819)^((85644632819-1)/83) ≠ 1 :=
      @power_ne_one 85644632819 2 ((85644632819-1)/83) [false,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h515931523 : (2 : ZMod 85644632819)^((85644632819-1)/515931523) ≠ 1 :=
      @power_ne_one 85644632819 2 ((85644632819-1)/515931523) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime83,h83,prime515931523,h515931523,True.intro⟩

theorem prime85659366769 : Nat.Prime 85659366769 := by
  apply prime_of_checked 85659366769 13 [2,2,2,2,3,41,43526101] (by decide +kernel)
  · exact @power_one 85659366769 13 (85659366769-1) [false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 85659366769)^((85659366769-1)/2) ≠ 1 :=
      @power_ne_one 85659366769 13 ((85659366769-1)/2) [false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 85659366769)^((85659366769-1)/3) ≠ 1 :=
      @power_ne_one 85659366769 13 ((85659366769-1)/3) [false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (13 : ZMod 85659366769)^((85659366769-1)/41) ≠ 1 :=
      @power_ne_one 85659366769 13 ((85659366769-1)/41) [false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43526101 : (13 : ZMod 85659366769)^((85659366769-1)/43526101) ≠ 1 :=
      @power_ne_one 85659366769 13 ((85659366769-1)/43526101) [false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime41,h41,prime43526101,h43526101,True.intro⟩

theorem prime85659552217 : Nat.Prime 85659552217 := by
  apply prime_of_checked 85659552217 5 [2,2,2,3,3,3,3,7,463,40787] (by decide +kernel)
  · exact @power_one 85659552217 5 (85659552217-1) [false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 85659552217)^((85659552217-1)/2) ≠ 1 :=
      @power_ne_one 85659552217 5 ((85659552217-1)/2) [false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 85659552217)^((85659552217-1)/3) ≠ 1 :=
      @power_ne_one 85659552217 5 ((85659552217-1)/3) [false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 85659552217)^((85659552217-1)/7) ≠ 1 :=
      @power_ne_one 85659552217 5 ((85659552217-1)/7) [false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h463 : (5 : ZMod 85659552217)^((85659552217-1)/463) ≠ 1 :=
      @power_ne_one 85659552217 5 ((85659552217-1)/463) [false,false,false,true,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h40787 : (5 : ZMod 85659552217)^((85659552217-1)/40787) ≠ 1 :=
      @power_ne_one 85659552217 5 ((85659552217-1)/40787) [false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime463,h463,prime40787,h40787,True.intro⟩

theorem prime85659560603 : Nat.Prime 85659560603 := by
  apply prime_of_checked 85659560603 5 [2,7,7,11,79461559] (by decide +kernel)
  · exact @power_one 85659560603 5 (85659560603-1) [false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 85659560603)^((85659560603-1)/2) ≠ 1 :=
      @power_ne_one 85659560603 5 ((85659560603-1)/2) [true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 85659560603)^((85659560603-1)/7) ≠ 1 :=
      @power_ne_one 85659560603 5 ((85659560603-1)/7) [false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 85659560603)^((85659560603-1)/11) ≠ 1 :=
      @power_ne_one 85659560603 5 ((85659560603-1)/11) [false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79461559 : (5 : ZMod 85659560603)^((85659560603-1)/79461559) ≠ 1 :=
      @power_ne_one 85659560603 5 ((85659560603-1)/79461559) [false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime11,h11,prime79461559,h79461559,True.intro⟩

end A154258.ThreePrime316853
