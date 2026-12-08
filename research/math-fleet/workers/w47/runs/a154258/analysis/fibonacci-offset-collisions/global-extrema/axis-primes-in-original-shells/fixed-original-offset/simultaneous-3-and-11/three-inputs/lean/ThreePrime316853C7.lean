import Mathlib
import ThreePrime316853C6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime704101 : Nat.Prime 704101 := by
  apply prime_of_checked 704101 2 [2,2,3,5,5,2347] (by decide +kernel)
  · exact @power_one 704101 2 (704101-1) [false,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 704101)^((704101-1)/2) ≠ 1 :=
      @power_ne_one 704101 2 ((704101-1)/2) [false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 704101)^((704101-1)/3) ≠ 1 :=
      @power_ne_one 704101 2 ((704101-1)/3) [false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 704101)^((704101-1)/5) ≠ 1 :=
      @power_ne_one 704101 2 ((704101-1)/5) [false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2347 : (2 : ZMod 704101)^((704101-1)/2347) ≠ 1 :=
      @power_ne_one 704101 2 ((704101-1)/2347) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime2347,h2347,True.intro⟩

theorem prime783131 : Nat.Prime 783131 := by
  apply prime_of_checked 783131 2 [2,5,71,1103] (by decide +kernel)
  · exact @power_one 783131 2 (783131-1) [false,true,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 783131)^((783131-1)/2) ≠ 1 :=
      @power_ne_one 783131 2 ((783131-1)/2) [true,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 783131)^((783131-1)/5) ≠ 1 :=
      @power_ne_one 783131 2 ((783131-1)/5) [false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 783131)^((783131-1)/71) ≠ 1 :=
      @power_ne_one 783131 2 ((783131-1)/71) [false,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1103 : (2 : ZMod 783131)^((783131-1)/1103) ≠ 1 :=
      @power_ne_one 783131 2 ((783131-1)/1103) [false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime71,h71,prime1103,h1103,True.intro⟩

theorem prime867773 : Nat.Prime 867773 := by
  apply prime_of_checked 867773 2 [2,2,59,3677] (by decide +kernel)
  · exact @power_one 867773 2 (867773-1) [false,false,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 867773)^((867773-1)/2) ≠ 1 :=
      @power_ne_one 867773 2 ((867773-1)/2) [false,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 867773)^((867773-1)/59) ≠ 1 :=
      @power_ne_one 867773 2 ((867773-1)/59) [false,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3677 : (2 : ZMod 867773)^((867773-1)/3677) ≠ 1 :=
      @power_ne_one 867773 2 ((867773-1)/3677) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime59,h59,prime3677,h3677,True.intro⟩

theorem prime964253 : Nat.Prime 964253 := by
  apply prime_of_checked 964253 2 [2,2,23,47,223] (by decide +kernel)
  · exact @power_one 964253 2 (964253-1) [false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 964253)^((964253-1)/2) ≠ 1 :=
      @power_ne_one 964253 2 ((964253-1)/2) [false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 964253)^((964253-1)/23) ≠ 1 :=
      @power_ne_one 964253 2 ((964253-1)/23) [false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 964253)^((964253-1)/47) ≠ 1 :=
      @power_ne_one 964253 2 ((964253-1)/47) [false,false,true,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 964253)^((964253-1)/223) ≠ 1 :=
      @power_ne_one 964253 2 ((964253-1)/223) [false,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23,h23,prime47,h47,prime223,h223,True.intro⟩

theorem prime968017 : Nat.Prime 968017 := by
  apply prime_of_checked 968017 10 [2,2,2,2,3,7,43,67] (by decide +kernel)
  · exact @power_one 968017 10 (968017-1) [false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 968017)^((968017-1)/2) ≠ 1 :=
      @power_ne_one 968017 10 ((968017-1)/2) [false,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 968017)^((968017-1)/3) ≠ 1 :=
      @power_ne_one 968017 10 ((968017-1)/3) [false,false,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 968017)^((968017-1)/7) ≠ 1 :=
      @power_ne_one 968017 10 ((968017-1)/7) [false,false,false,false,true,true,false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (10 : ZMod 968017)^((968017-1)/43) ≠ 1 :=
      @power_ne_one 968017 10 ((968017-1)/43) [false,false,false,false,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (10 : ZMod 968017)^((968017-1)/67) ≠ 1 :=
      @power_ne_one 968017 10 ((968017-1)/67) [false,false,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime43,h43,prime67,h67,True.intro⟩

theorem prime977593 : Nat.Prime 977593 := by
  apply prime_of_checked 977593 10 [2,2,2,3,7,11,23,23] (by decide +kernel)
  · exact @power_one 977593 10 (977593-1) [false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 977593)^((977593-1)/2) ≠ 1 :=
      @power_ne_one 977593 10 ((977593-1)/2) [false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 977593)^((977593-1)/3) ≠ 1 :=
      @power_ne_one 977593 10 ((977593-1)/3) [false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 977593)^((977593-1)/7) ≠ 1 :=
      @power_ne_one 977593 10 ((977593-1)/7) [false,false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 977593)^((977593-1)/11) ≠ 1 :=
      @power_ne_one 977593 10 ((977593-1)/11) [false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 977593)^((977593-1)/23) ≠ 1 :=
      @power_ne_one 977593 10 ((977593-1)/23) [false,false,false,true,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime23,h23,prime23,h23,True.intro⟩

theorem prime1015463 : Nat.Prime 1015463 := by
  apply prime_of_checked 1015463 5 [2,7,72533] (by decide +kernel)
  · exact @power_one 1015463 5 (1015463-1) [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1015463)^((1015463-1)/2) ≠ 1 :=
      @power_ne_one 1015463 5 ((1015463-1)/2) [true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 1015463)^((1015463-1)/7) ≠ 1 :=
      @power_ne_one 1015463 5 ((1015463-1)/7) [false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h72533 : (5 : ZMod 1015463)^((1015463-1)/72533) ≠ 1 :=
      @power_ne_one 1015463 5 ((1015463-1)/72533) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime72533,h72533,True.intro⟩

theorem prime1140721 : Nat.Prime 1140721 := by
  apply prime_of_checked 1140721 22 [2,2,2,2,3,5,7,7,97] (by decide +kernel)
  · exact @power_one 1140721 22 (1140721-1) [false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (22 : ZMod 1140721)^((1140721-1)/2) ≠ 1 :=
      @power_ne_one 1140721 22 ((1140721-1)/2) [false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 1140721)^((1140721-1)/3) ≠ 1 :=
      @power_ne_one 1140721 22 ((1140721-1)/3) [false,false,false,false,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 1140721)^((1140721-1)/5) ≠ 1 :=
      @power_ne_one 1140721 22 ((1140721-1)/5) [false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (22 : ZMod 1140721)^((1140721-1)/7) ≠ 1 :=
      @power_ne_one 1140721 22 ((1140721-1)/7) [false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (22 : ZMod 1140721)^((1140721-1)/97) ≠ 1 :=
      @power_ne_one 1140721 22 ((1140721-1)/97) [false,false,false,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime97,h97,True.intro⟩

theorem prime1212517 : Nat.Prime 1212517 := by
  apply prime_of_checked 1212517 2 [2,2,3,3,3,103,109] (by decide +kernel)
  · exact @power_one 1212517 2 (1212517-1) [false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1212517)^((1212517-1)/2) ≠ 1 :=
      @power_ne_one 1212517 2 ((1212517-1)/2) [false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1212517)^((1212517-1)/3) ≠ 1 :=
      @power_ne_one 1212517 2 ((1212517-1)/3) [false,false,true,true,false,false,true,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 1212517)^((1212517-1)/103) ≠ 1 :=
      @power_ne_one 1212517 2 ((1212517-1)/103) [false,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 1212517)^((1212517-1)/109) ≠ 1 :=
      @power_ne_one 1212517 2 ((1212517-1)/109) [false,false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime103,h103,prime109,h109,True.intro⟩

theorem prime1214441 : Nat.Prime 1214441 := by
  apply prime_of_checked 1214441 3 [2,2,2,5,97,313] (by decide +kernel)
  · exact @power_one 1214441 3 (1214441-1) [false,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1214441)^((1214441-1)/2) ≠ 1 :=
      @power_ne_one 1214441 3 ((1214441-1)/2) [false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1214441)^((1214441-1)/5) ≠ 1 :=
      @power_ne_one 1214441 3 ((1214441-1)/5) [false,false,false,true,false,false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 1214441)^((1214441-1)/97) ≠ 1 :=
      @power_ne_one 1214441 3 ((1214441-1)/97) [false,false,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 1214441)^((1214441-1)/313) ≠ 1 :=
      @power_ne_one 1214441 3 ((1214441-1)/313) [false,false,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime97,h97,prime313,h313,True.intro⟩

theorem prime1354471 : Nat.Prime 1354471 := by
  apply prime_of_checked 1354471 3 [2,3,5,13,23,151] (by decide +kernel)
  · exact @power_one 1354471 3 (1354471-1) [false,true,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1354471)^((1354471-1)/2) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/2) [true,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1354471)^((1354471-1)/3) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/3) [false,true,false,false,false,true,false,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1354471)^((1354471-1)/5) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/5) [false,true,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1354471)^((1354471-1)/13) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/13) [false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 1354471)^((1354471-1)/23) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/23) [false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 1354471)^((1354471-1)/151) ≠ 1 :=
      @power_ne_one 1354471 3 ((1354471-1)/151) [false,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime13,h13,prime23,h23,prime151,h151,True.intro⟩

theorem prime1523801 : Nat.Prime 1523801 := by
  apply prime_of_checked 1523801 6 [2,2,2,5,5,19,401] (by decide +kernel)
  · exact @power_one 1523801 6 (1523801-1) [false,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1523801)^((1523801-1)/2) ≠ 1 :=
      @power_ne_one 1523801 6 ((1523801-1)/2) [false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1523801)^((1523801-1)/5) ≠ 1 :=
      @power_ne_one 1523801 6 ((1523801-1)/5) [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 1523801)^((1523801-1)/19) ≠ 1 :=
      @power_ne_one 1523801 6 ((1523801-1)/19) [false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h401 : (6 : ZMod 1523801)^((1523801-1)/401) ≠ 1 :=
      @power_ne_one 1523801 6 ((1523801-1)/401) [false,false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime19,h19,prime401,h401,True.intro⟩

theorem prime1566263 : Nat.Prime 1566263 := by
  apply prime_of_checked 1566263 5 [2,783131] (by decide +kernel)
  · exact @power_one 1566263 5 (1566263-1) [false,true,true,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1566263)^((1566263-1)/2) ≠ 1 :=
      @power_ne_one 1566263 5 ((1566263-1)/2) [true,true,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h783131 : (5 : ZMod 1566263)^((1566263-1)/783131) ≠ 1 :=
      @power_ne_one 1566263 5 ((1566263-1)/783131) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime783131,h783131,True.intro⟩

theorem prime1588133 : Nat.Prime 1588133 := by
  apply prime_of_checked 1588133 2 [2,2,7,13,4363] (by decide +kernel)
  · exact @power_one 1588133 2 (1588133-1) [false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1588133)^((1588133-1)/2) ≠ 1 :=
      @power_ne_one 1588133 2 ((1588133-1)/2) [false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1588133)^((1588133-1)/7) ≠ 1 :=
      @power_ne_one 1588133 2 ((1588133-1)/7) [false,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1588133)^((1588133-1)/13) ≠ 1 :=
      @power_ne_one 1588133 2 ((1588133-1)/13) [false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4363 : (2 : ZMod 1588133)^((1588133-1)/4363) ≠ 1 :=
      @power_ne_one 1588133 2 ((1588133-1)/4363) [false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime13,h13,prime4363,h4363,True.intro⟩

theorem prime1720057 : Nat.Prime 1720057 := by
  apply prime_of_checked 1720057 7 [2,2,2,3,13,37,149] (by decide +kernel)
  · exact @power_one 1720057 7 (1720057-1) [false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1720057)^((1720057-1)/2) ≠ 1 :=
      @power_ne_one 1720057 7 ((1720057-1)/2) [false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1720057)^((1720057-1)/3) ≠ 1 :=
      @power_ne_one 1720057 7 ((1720057-1)/3) [false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 1720057)^((1720057-1)/13) ≠ 1 :=
      @power_ne_one 1720057 7 ((1720057-1)/13) [false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 1720057)^((1720057-1)/37) ≠ 1 :=
      @power_ne_one 1720057 7 ((1720057-1)/37) [false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (7 : ZMod 1720057)^((1720057-1)/149) ≠ 1 :=
      @power_ne_one 1720057 7 ((1720057-1)/149) [false,false,false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime37,h37,prime149,h149,True.intro⟩

theorem prime1823681 : Nat.Prime 1823681 := by
  apply prime_of_checked 1823681 3 [2,2,2,2,2,2,5,41,139] (by decide +kernel)
  · exact @power_one 1823681 3 (1823681-1) [false,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1823681)^((1823681-1)/2) ≠ 1 :=
      @power_ne_one 1823681 3 ((1823681-1)/2) [false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1823681)^((1823681-1)/5) ≠ 1 :=
      @power_ne_one 1823681 3 ((1823681-1)/5) [false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 1823681)^((1823681-1)/41) ≠ 1 :=
      @power_ne_one 1823681 3 ((1823681-1)/41) [false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 1823681)^((1823681-1)/139) ≠ 1 :=
      @power_ne_one 1823681 3 ((1823681-1)/139) [false,false,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime41,h41,prime139,h139,True.intro⟩

theorem prime1866757 : Nat.Prime 1866757 := by
  apply prime_of_checked 1866757 5 [2,2,3,73,2131] (by decide +kernel)
  · exact @power_one 1866757 5 (1866757-1) [false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1866757)^((1866757-1)/2) ≠ 1 :=
      @power_ne_one 1866757 5 ((1866757-1)/2) [false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1866757)^((1866757-1)/3) ≠ 1 :=
      @power_ne_one 1866757 5 ((1866757-1)/3) [false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 1866757)^((1866757-1)/73) ≠ 1 :=
      @power_ne_one 1866757 5 ((1866757-1)/73) [false,false,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2131 : (5 : ZMod 1866757)^((1866757-1)/2131) ≠ 1 :=
      @power_ne_one 1866757 5 ((1866757-1)/2131) [false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime73,h73,prime2131,h2131,True.intro⟩

theorem prime1912499 : Nat.Prime 1912499 := by
  apply prime_of_checked 1912499 2 [2,7,136607] (by decide +kernel)
  · exact @power_one 1912499 2 (1912499-1) [false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1912499)^((1912499-1)/2) ≠ 1 :=
      @power_ne_one 1912499 2 ((1912499-1)/2) [true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1912499)^((1912499-1)/7) ≠ 1 :=
      @power_ne_one 1912499 2 ((1912499-1)/7) [false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h136607 : (2 : ZMod 1912499)^((1912499-1)/136607) ≠ 1 :=
      @power_ne_one 1912499 2 ((1912499-1)/136607) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime136607,h136607,True.intro⟩

theorem prime1982051 : Nat.Prime 1982051 := by
  apply prime_of_checked 1982051 2 [2,5,5,7,7,809] (by decide +kernel)
  · exact @power_one 1982051 2 (1982051-1) [false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1982051)^((1982051-1)/2) ≠ 1 :=
      @power_ne_one 1982051 2 ((1982051-1)/2) [true,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1982051)^((1982051-1)/5) ≠ 1 :=
      @power_ne_one 1982051 2 ((1982051-1)/5) [false,true,false,true,true,true,true,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1982051)^((1982051-1)/7) ≠ 1 :=
      @power_ne_one 1982051 2 ((1982051-1)/7) [false,true,true,true,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h809 : (2 : ZMod 1982051)^((1982051-1)/809) ≠ 1 :=
      @power_ne_one 1982051 2 ((1982051-1)/809) [false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime7,h7,prime809,h809,True.intro⟩

theorem prime2043047 : Nat.Prime 2043047 := by
  apply prime_of_checked 2043047 5 [2,349,2927] (by decide +kernel)
  · exact @power_one 2043047 5 (2043047-1) [false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2043047)^((2043047-1)/2) ≠ 1 :=
      @power_ne_one 2043047 5 ((2043047-1)/2) [true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h349 : (5 : ZMod 2043047)^((2043047-1)/349) ≠ 1 :=
      @power_ne_one 2043047 5 ((2043047-1)/349) [false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2927 : (5 : ZMod 2043047)^((2043047-1)/2927) ≠ 1 :=
      @power_ne_one 2043047 5 ((2043047-1)/2927) [false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime349,h349,prime2927,h2927,True.intro⟩

theorem prime2142463 : Nat.Prime 2142463 := by
  apply prime_of_checked 2142463 5 [2,3,7,29,1759] (by decide +kernel)
  · exact @power_one 2142463 5 (2142463-1) [false,true,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2142463)^((2142463-1)/2) ≠ 1 :=
      @power_ne_one 2142463 5 ((2142463-1)/2) [true,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2142463)^((2142463-1)/3) ≠ 1 :=
      @power_ne_one 2142463 5 ((2142463-1)/3) [false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2142463)^((2142463-1)/7) ≠ 1 :=
      @power_ne_one 2142463 5 ((2142463-1)/7) [false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 2142463)^((2142463-1)/29) ≠ 1 :=
      @power_ne_one 2142463 5 ((2142463-1)/29) [false,true,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1759 : (5 : ZMod 2142463)^((2142463-1)/1759) ≠ 1 :=
      @power_ne_one 2142463 5 ((2142463-1)/1759) [false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime29,h29,prime1759,h1759,True.intro⟩

theorem prime2349091 : Nat.Prime 2349091 := by
  apply prime_of_checked 2349091 12 [2,3,3,5,43,607] (by decide +kernel)
  · exact @power_one 2349091 12 (2349091-1) [false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 2349091)^((2349091-1)/2) ≠ 1 :=
      @power_ne_one 2349091 12 ((2349091-1)/2) [true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 2349091)^((2349091-1)/3) ≠ 1 :=
      @power_ne_one 2349091 12 ((2349091-1)/3) [false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 2349091)^((2349091-1)/5) ≠ 1 :=
      @power_ne_one 2349091 12 ((2349091-1)/5) [false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (12 : ZMod 2349091)^((2349091-1)/43) ≠ 1 :=
      @power_ne_one 2349091 12 ((2349091-1)/43) [false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h607 : (12 : ZMod 2349091)^((2349091-1)/607) ≠ 1 :=
      @power_ne_one 2349091 12 ((2349091-1)/607) [false,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime43,h43,prime607,h607,True.intro⟩

theorem prime2414513 : Nat.Prime 2414513 := by
  apply prime_of_checked 2414513 3 [2,2,2,2,150907] (by decide +kernel)
  · exact @power_one 2414513 3 (2414513-1) [false,false,false,false,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2414513)^((2414513-1)/2) ≠ 1 :=
      @power_ne_one 2414513 3 ((2414513-1)/2) [false,false,false,true,true,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h150907 : (3 : ZMod 2414513)^((2414513-1)/150907) ≠ 1 :=
      @power_ne_one 2414513 3 ((2414513-1)/150907) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime150907,h150907,True.intro⟩

theorem prime2428883 : Nat.Prime 2428883 := by
  apply prime_of_checked 2428883 2 [2,1214441] (by decide +kernel)
  · exact @power_one 2428883 2 (2428883-1) [false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2428883)^((2428883-1)/2) ≠ 1 :=
      @power_ne_one 2428883 2 ((2428883-1)/2) [true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1214441 : (2 : ZMod 2428883)^((2428883-1)/1214441) ≠ 1 :=
      @power_ne_one 2428883 2 ((2428883-1)/1214441) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1214441,h1214441,True.intro⟩

theorem prime2760323 : Nat.Prime 2760323 := by
  apply prime_of_checked 2760323 2 [2,23,23,2609] (by decide +kernel)
  · exact @power_one 2760323 2 (2760323-1) [false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2760323)^((2760323-1)/2) ≠ 1 :=
      @power_ne_one 2760323 2 ((2760323-1)/2) [true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2760323)^((2760323-1)/23) ≠ 1 :=
      @power_ne_one 2760323 2 ((2760323-1)/23) [false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2609 : (2 : ZMod 2760323)^((2760323-1)/2609) ≠ 1 :=
      @power_ne_one 2760323 2 ((2760323-1)/2609) [false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime23,h23,prime2609,h2609,True.intro⟩

theorem prime2958247 : Nat.Prime 2958247 := by
  apply prime_of_checked 2958247 3 [2,3,3,149,1103] (by decide +kernel)
  · exact @power_one 2958247 3 (2958247-1) [false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2958247)^((2958247-1)/2) ≠ 1 :=
      @power_ne_one 2958247 3 ((2958247-1)/2) [true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2958247)^((2958247-1)/3) ≠ 1 :=
      @power_ne_one 2958247 3 ((2958247-1)/3) [false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 2958247)^((2958247-1)/149) ≠ 1 :=
      @power_ne_one 2958247 3 ((2958247-1)/149) [false,true,true,true,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1103 : (3 : ZMod 2958247)^((2958247-1)/1103) ≠ 1 :=
      @power_ne_one 2958247 3 ((2958247-1)/1103) [false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime149,h149,prime1103,h1103,True.intro⟩

theorem prime2987969 : Nat.Prime 2987969 := by
  apply prime_of_checked 2987969 3 [2,2,2,2,2,2,46687] (by decide +kernel)
  · exact @power_one 2987969 3 (2987969-1) [false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2987969)^((2987969-1)/2) ≠ 1 :=
      @power_ne_one 2987969 3 ((2987969-1)/2) [false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h46687 : (3 : ZMod 2987969)^((2987969-1)/46687) ≠ 1 :=
      @power_ne_one 2987969 3 ((2987969-1)/46687) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime46687,h46687,True.intro⟩

theorem prime3021773 : Nat.Prime 3021773 := by
  apply prime_of_checked 3021773 2 [2,2,13,58111] (by decide +kernel)
  · exact @power_one 3021773 2 (3021773-1) [false,false,true,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3021773)^((3021773-1)/2) ≠ 1 :=
      @power_ne_one 3021773 2 ((3021773-1)/2) [false,true,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 3021773)^((3021773-1)/13) ≠ 1 :=
      @power_ne_one 3021773 2 ((3021773-1)/13) [false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h58111 : (2 : ZMod 3021773)^((3021773-1)/58111) ≠ 1 :=
      @power_ne_one 3021773 2 ((3021773-1)/58111) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime58111,h58111,True.intro⟩

theorem prime3317147 : Nat.Prime 3317147 := by
  apply prime_of_checked 3317147 2 [2,7,41,5779] (by decide +kernel)
  · exact @power_one 3317147 2 (3317147-1) [false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3317147)^((3317147-1)/2) ≠ 1 :=
      @power_ne_one 3317147 2 ((3317147-1)/2) [true,false,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3317147)^((3317147-1)/7) ≠ 1 :=
      @power_ne_one 3317147 2 ((3317147-1)/7) [false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 3317147)^((3317147-1)/41) ≠ 1 :=
      @power_ne_one 3317147 2 ((3317147-1)/41) [false,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5779 : (2 : ZMod 3317147)^((3317147-1)/5779) ≠ 1 :=
      @power_ne_one 3317147 2 ((3317147-1)/5779) [false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime41,h41,prime5779,h5779,True.intro⟩

theorem prime3542969 : Nat.Prime 3542969 := by
  apply prime_of_checked 3542969 3 [2,2,2,11,13,19,163] (by decide +kernel)
  · exact @power_one 3542969 3 (3542969-1) [false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3542969)^((3542969-1)/2) ≠ 1 :=
      @power_ne_one 3542969 3 ((3542969-1)/2) [false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 3542969)^((3542969-1)/11) ≠ 1 :=
      @power_ne_one 3542969 3 ((3542969-1)/11) [false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 3542969)^((3542969-1)/13) ≠ 1 :=
      @power_ne_one 3542969 3 ((3542969-1)/13) [false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 3542969)^((3542969-1)/19) ≠ 1 :=
      @power_ne_one 3542969 3 ((3542969-1)/19) [false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (3 : ZMod 3542969)^((3542969-1)/163) ≠ 1 :=
      @power_ne_one 3542969 3 ((3542969-1)/163) [false,false,false,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime13,h13,prime19,h19,prime163,h163,True.intro⟩

theorem prime3600689 : Nat.Prime 3600689 := by
  apply prime_of_checked 3600689 3 [2,2,2,2,7,13,2473] (by decide +kernel)
  · exact @power_one 3600689 3 (3600689-1) [false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3600689)^((3600689-1)/2) ≠ 1 :=
      @power_ne_one 3600689 3 ((3600689-1)/2) [false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3600689)^((3600689-1)/7) ≠ 1 :=
      @power_ne_one 3600689 3 ((3600689-1)/7) [false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 3600689)^((3600689-1)/13) ≠ 1 :=
      @power_ne_one 3600689 3 ((3600689-1)/13) [false,false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2473 : (3 : ZMod 3600689)^((3600689-1)/2473) ≠ 1 :=
      @power_ne_one 3600689 3 ((3600689-1)/2473) [false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime13,h13,prime2473,h2473,True.intro⟩

theorem prime3872647 : Nat.Prime 3872647 := by
  apply prime_of_checked 3872647 3 [2,3,3,61,3527] (by decide +kernel)
  · exact @power_one 3872647 3 (3872647-1) [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3872647)^((3872647-1)/2) ≠ 1 :=
      @power_ne_one 3872647 3 ((3872647-1)/2) [true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3872647)^((3872647-1)/3) ≠ 1 :=
      @power_ne_one 3872647 3 ((3872647-1)/3) [false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 3872647)^((3872647-1)/61) ≠ 1 :=
      @power_ne_one 3872647 3 ((3872647-1)/61) [false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3527 : (3 : ZMod 3872647)^((3872647-1)/3527) ≠ 1 :=
      @power_ne_one 3872647 3 ((3872647-1)/3527) [false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime61,h61,prime3527,h3527,True.intro⟩

theorem prime3874393 : Nat.Prime 3874393 := by
  apply prime_of_checked 3874393 5 [2,2,2,3,3,3,3,3,1993] (by decide +kernel)
  · exact @power_one 3874393 5 (3874393-1) [false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3874393)^((3874393-1)/2) ≠ 1 :=
      @power_ne_one 3874393 5 ((3874393-1)/2) [false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3874393)^((3874393-1)/3) ≠ 1 :=
      @power_ne_one 3874393 5 ((3874393-1)/3) [false,false,false,true,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1993 : (5 : ZMod 3874393)^((3874393-1)/1993) ≠ 1 :=
      @power_ne_one 3874393 5 ((3874393-1)/1993) [false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime1993,h1993,True.intro⟩

theorem prime3938707 : Nat.Prime 3938707 := by
  apply prime_of_checked 3938707 3 [2,3,3,3,3,41,593] (by decide +kernel)
  · exact @power_one 3938707 3 (3938707-1) [false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3938707)^((3938707-1)/2) ≠ 1 :=
      @power_ne_one 3938707 3 ((3938707-1)/2) [true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3938707)^((3938707-1)/3) ≠ 1 :=
      @power_ne_one 3938707 3 ((3938707-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 3938707)^((3938707-1)/41) ≠ 1 :=
      @power_ne_one 3938707 3 ((3938707-1)/41) [false,true,false,false,false,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h593 : (3 : ZMod 3938707)^((3938707-1)/593) ≠ 1 :=
      @power_ne_one 3938707 3 ((3938707-1)/593) [false,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime41,h41,prime593,h593,True.intro⟩

theorem prime5206639 : Nat.Prime 5206639 := by
  apply prime_of_checked 5206639 3 [2,3,867773] (by decide +kernel)
  · exact @power_one 5206639 3 (5206639-1) [false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5206639)^((5206639-1)/2) ≠ 1 :=
      @power_ne_one 5206639 3 ((5206639-1)/2) [true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5206639)^((5206639-1)/3) ≠ 1 :=
      @power_ne_one 5206639 3 ((5206639-1)/3) [false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h867773 : (3 : ZMod 5206639)^((5206639-1)/867773) ≠ 1 :=
      @power_ne_one 5206639 3 ((5206639-1)/867773) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime867773,h867773,True.intro⟩

theorem prime6344171 : Nat.Prime 6344171 := by
  apply prime_of_checked 6344171 2 [2,5,7,90631] (by decide +kernel)
  · exact @power_one 6344171 2 (6344171-1) [false,true,false,true,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6344171)^((6344171-1)/2) ≠ 1 :=
      @power_ne_one 6344171 2 ((6344171-1)/2) [true,false,true,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 6344171)^((6344171-1)/5) ≠ 1 :=
      @power_ne_one 6344171 2 ((6344171-1)/5) [false,true,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 6344171)^((6344171-1)/7) ≠ 1 :=
      @power_ne_one 6344171 2 ((6344171-1)/7) [false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h90631 : (2 : ZMod 6344171)^((6344171-1)/90631) ≠ 1 :=
      @power_ne_one 6344171 2 ((6344171-1)/90631) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime90631,h90631,True.intro⟩

theorem prime6487837 : Nat.Prime 6487837 := by
  apply prime_of_checked 6487837 2 [2,2,3,53,101,101] (by decide +kernel)
  · exact @power_one 6487837 2 (6487837-1) [false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6487837)^((6487837-1)/2) ≠ 1 :=
      @power_ne_one 6487837 2 ((6487837-1)/2) [false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6487837)^((6487837-1)/3) ≠ 1 :=
      @power_ne_one 6487837 2 ((6487837-1)/3) [false,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 6487837)^((6487837-1)/53) ≠ 1 :=
      @power_ne_one 6487837 2 ((6487837-1)/53) [false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 6487837)^((6487837-1)/101) ≠ 1 :=
      @power_ne_one 6487837 2 ((6487837-1)/101) [false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime53,h53,prime101,h101,prime101,h101,True.intro⟩

theorem prime9500317 : Nat.Prime 9500317 := by
  apply prime_of_checked 9500317 11 [2,2,3,7,7,107,151] (by decide +kernel)
  · exact @power_one 9500317 11 (9500317-1) [false,false,true,true,true,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 9500317)^((9500317-1)/2) ≠ 1 :=
      @power_ne_one 9500317 11 ((9500317-1)/2) [false,true,true,true,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 9500317)^((9500317-1)/3) ≠ 1 :=
      @power_ne_one 9500317 11 ((9500317-1)/3) [false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 9500317)^((9500317-1)/7) ≠ 1 :=
      @power_ne_one 9500317 11 ((9500317-1)/7) [false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 9500317)^((9500317-1)/107) ≠ 1 :=
      @power_ne_one 9500317 11 ((9500317-1)/107) [false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (11 : ZMod 9500317)^((9500317-1)/151) ≠ 1 :=
      @power_ne_one 9500317 11 ((9500317-1)/151) [false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime107,h107,prime151,h151,True.intro⟩

theorem prime9915907 : Nat.Prime 9915907 := by
  apply prime_of_checked 9915907 2 [2,3,7,11,13,13,127] (by decide +kernel)
  · exact @power_one 9915907 2 (9915907-1) [false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9915907)^((9915907-1)/2) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/2) [true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 9915907)^((9915907-1)/3) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/3) [false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 9915907)^((9915907-1)/7) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/7) [false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 9915907)^((9915907-1)/11) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/11) [false,true,true,false,false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 9915907)^((9915907-1)/13) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/13) [false,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 9915907)^((9915907-1)/127) ≠ 1 :=
      @power_ne_one 9915907 2 ((9915907-1)/127) [false,true,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime13,h13,prime13,h13,prime127,h127,True.intro⟩

theorem prime10843447 : Nat.Prime 10843447 := by
  apply prime_of_checked 10843447 3 [2,3,709,2549] (by decide +kernel)
  · exact @power_one 10843447 3 (10843447-1) [false,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10843447)^((10843447-1)/2) ≠ 1 :=
      @power_ne_one 10843447 3 ((10843447-1)/2) [true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10843447)^((10843447-1)/3) ≠ 1 :=
      @power_ne_one 10843447 3 ((10843447-1)/3) [false,true,false,false,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h709 : (3 : ZMod 10843447)^((10843447-1)/709) ≠ 1 :=
      @power_ne_one 10843447 3 ((10843447-1)/709) [false,true,true,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2549 : (3 : ZMod 10843447)^((10843447-1)/2549) ≠ 1 :=
      @power_ne_one 10843447 3 ((10843447-1)/2549) [false,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime709,h709,prime2549,h2549,True.intro⟩

end A154258.ThreePrime316853
