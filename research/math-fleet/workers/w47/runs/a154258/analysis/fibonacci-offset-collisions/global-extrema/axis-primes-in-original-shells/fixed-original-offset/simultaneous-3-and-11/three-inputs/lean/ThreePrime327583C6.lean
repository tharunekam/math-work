import Mathlib
import ThreePrime327583C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime72229 : Nat.Prime 72229 := by
  apply prime_of_checked 72229 2 [2,2,3,13,463] (by decide +kernel)
  · exact @power_one 72229 2 (72229-1) [false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 72229)^((72229-1)/2) ≠ 1 :=
      @power_ne_one 72229 2 ((72229-1)/2) [false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 72229)^((72229-1)/3) ≠ 1 :=
      @power_ne_one 72229 2 ((72229-1)/3) [false,false,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 72229)^((72229-1)/13) ≠ 1 :=
      @power_ne_one 72229 2 ((72229-1)/13) [false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h463 : (2 : ZMod 72229)^((72229-1)/463) ≠ 1 :=
      @power_ne_one 72229 2 ((72229-1)/463) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime463,h463,True.intro⟩

theorem prime78901 : Nat.Prime 78901 := by
  apply prime_of_checked 78901 10 [2,2,3,5,5,263] (by decide +kernel)
  · exact @power_one 78901 10 (78901-1) [false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 78901)^((78901-1)/2) ≠ 1 :=
      @power_ne_one 78901 10 ((78901-1)/2) [false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 78901)^((78901-1)/3) ≠ 1 :=
      @power_ne_one 78901 10 ((78901-1)/3) [false,false,true,true,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 78901)^((78901-1)/5) ≠ 1 :=
      @power_ne_one 78901 10 ((78901-1)/5) [false,false,true,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (10 : ZMod 78901)^((78901-1)/263) ≠ 1 :=
      @power_ne_one 78901 10 ((78901-1)/263) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime263,h263,True.intro⟩

theorem prime81013 : Nat.Prime 81013 := by
  apply prime_of_checked 81013 6 [2,2,3,43,157] (by decide +kernel)
  · exact @power_one 81013 6 (81013-1) [false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 81013)^((81013-1)/2) ≠ 1 :=
      @power_ne_one 81013 6 ((81013-1)/2) [false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 81013)^((81013-1)/3) ≠ 1 :=
      @power_ne_one 81013 6 ((81013-1)/3) [false,false,true,true,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 81013)^((81013-1)/43) ≠ 1 :=
      @power_ne_one 81013 6 ((81013-1)/43) [false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (6 : ZMod 81013)^((81013-1)/157) ≠ 1 :=
      @power_ne_one 81013 6 ((81013-1)/157) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime157,h157,True.intro⟩

theorem prime84457 : Nat.Prime 84457 := by
  apply prime_of_checked 84457 5 [2,2,2,3,3,3,17,23] (by decide +kernel)
  · exact @power_one 84457 5 (84457-1) [false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 84457)^((84457-1)/2) ≠ 1 :=
      @power_ne_one 84457 5 ((84457-1)/2) [false,false,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 84457)^((84457-1)/3) ≠ 1 :=
      @power_ne_one 84457 5 ((84457-1)/3) [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 84457)^((84457-1)/17) ≠ 1 :=
      @power_ne_one 84457 5 ((84457-1)/17) [false,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 84457)^((84457-1)/23) ≠ 1 :=
      @power_ne_one 84457 5 ((84457-1)/23) [false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime17,h17,prime23,h23,True.intro⟩

theorem prime88261 : Nat.Prime 88261 := by
  apply prime_of_checked 88261 2 [2,2,3,5,1471] (by decide +kernel)
  · exact @power_one 88261 2 (88261-1) [false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 88261)^((88261-1)/2) ≠ 1 :=
      @power_ne_one 88261 2 ((88261-1)/2) [false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 88261)^((88261-1)/3) ≠ 1 :=
      @power_ne_one 88261 2 ((88261-1)/3) [false,false,true,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 88261)^((88261-1)/5) ≠ 1 :=
      @power_ne_one 88261 2 ((88261-1)/5) [false,false,true,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1471 : (2 : ZMod 88261)^((88261-1)/1471) ≠ 1 :=
      @power_ne_one 88261 2 ((88261-1)/1471) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime1471,h1471,True.intro⟩

theorem prime99497 : Nat.Prime 99497 := by
  apply prime_of_checked 99497 3 [2,2,2,12437] (by decide +kernel)
  · exact @power_one 99497 3 (99497-1) [false,false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 99497)^((99497-1)/2) ≠ 1 :=
      @power_ne_one 99497 3 ((99497-1)/2) [false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12437 : (3 : ZMod 99497)^((99497-1)/12437) ≠ 1 :=
      @power_ne_one 99497 3 ((99497-1)/12437) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime12437,h12437,True.intro⟩

theorem prime99907 : Nat.Prime 99907 := by
  apply prime_of_checked 99907 2 [2,3,16651] (by decide +kernel)
  · exact @power_one 99907 2 (99907-1) [false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99907)^((99907-1)/2) ≠ 1 :=
      @power_ne_one 99907 2 ((99907-1)/2) [true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99907)^((99907-1)/3) ≠ 1 :=
      @power_ne_one 99907 2 ((99907-1)/3) [false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16651 : (2 : ZMod 99907)^((99907-1)/16651) ≠ 1 :=
      @power_ne_one 99907 2 ((99907-1)/16651) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime16651,h16651,True.intro⟩

theorem prime124799 : Nat.Prime 124799 := by
  apply prime_of_checked 124799 11 [2,23,2713] (by decide +kernel)
  · exact @power_one 124799 11 (124799-1) [false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 124799)^((124799-1)/2) ≠ 1 :=
      @power_ne_one 124799 11 ((124799-1)/2) [true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 124799)^((124799-1)/23) ≠ 1 :=
      @power_ne_one 124799 11 ((124799-1)/23) [false,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2713 : (11 : ZMod 124799)^((124799-1)/2713) ≠ 1 :=
      @power_ne_one 124799 11 ((124799-1)/2713) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime2713,h2713,True.intro⟩

theorem prime126781 : Nat.Prime 126781 := by
  apply prime_of_checked 126781 2 [2,2,3,5,2113] (by decide +kernel)
  · exact @power_one 126781 2 (126781-1) [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 126781)^((126781-1)/2) ≠ 1 :=
      @power_ne_one 126781 2 ((126781-1)/2) [false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 126781)^((126781-1)/3) ≠ 1 :=
      @power_ne_one 126781 2 ((126781-1)/3) [false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 126781)^((126781-1)/5) ≠ 1 :=
      @power_ne_one 126781 2 ((126781-1)/5) [false,false,true,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2113 : (2 : ZMod 126781)^((126781-1)/2113) ≠ 1 :=
      @power_ne_one 126781 2 ((126781-1)/2113) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime2113,h2113,True.intro⟩

theorem prime134219 : Nat.Prime 134219 := by
  apply prime_of_checked 134219 2 [2,7,9587] (by decide +kernel)
  · exact @power_one 134219 2 (134219-1) [false,true,false,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 134219)^((134219-1)/2) ≠ 1 :=
      @power_ne_one 134219 2 ((134219-1)/2) [true,false,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 134219)^((134219-1)/7) ≠ 1 :=
      @power_ne_one 134219 2 ((134219-1)/7) [false,true,true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9587 : (2 : ZMod 134219)^((134219-1)/9587) ≠ 1 :=
      @power_ne_one 134219 2 ((134219-1)/9587) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime9587,h9587,True.intro⟩

theorem prime172877 : Nat.Prime 172877 := by
  apply prime_of_checked 172877 2 [2,2,11,3929] (by decide +kernel)
  · exact @power_one 172877 2 (172877-1) [false,false,true,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 172877)^((172877-1)/2) ≠ 1 :=
      @power_ne_one 172877 2 ((172877-1)/2) [false,true,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 172877)^((172877-1)/11) ≠ 1 :=
      @power_ne_one 172877 2 ((172877-1)/11) [false,false,true,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3929 : (2 : ZMod 172877)^((172877-1)/3929) ≠ 1 :=
      @power_ne_one 172877 2 ((172877-1)/3929) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime3929,h3929,True.intro⟩

theorem prime178351 : Nat.Prime 178351 := by
  apply prime_of_checked 178351 6 [2,3,5,5,29,41] (by decide +kernel)
  · exact @power_one 178351 6 (178351-1) [false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 178351)^((178351-1)/2) ≠ 1 :=
      @power_ne_one 178351 6 ((178351-1)/2) [true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 178351)^((178351-1)/3) ≠ 1 :=
      @power_ne_one 178351 6 ((178351-1)/3) [false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 178351)^((178351-1)/5) ≠ 1 :=
      @power_ne_one 178351 6 ((178351-1)/5) [false,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (6 : ZMod 178351)^((178351-1)/29) ≠ 1 :=
      @power_ne_one 178351 6 ((178351-1)/29) [false,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (6 : ZMod 178351)^((178351-1)/41) ≠ 1 :=
      @power_ne_one 178351 6 ((178351-1)/41) [false,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime29,h29,prime41,h41,True.intro⟩

theorem prime184117 : Nat.Prime 184117 := by
  apply prime_of_checked 184117 2 [2,2,3,67,229] (by decide +kernel)
  · exact @power_one 184117 2 (184117-1) [false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 184117)^((184117-1)/2) ≠ 1 :=
      @power_ne_one 184117 2 ((184117-1)/2) [false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 184117)^((184117-1)/3) ≠ 1 :=
      @power_ne_one 184117 2 ((184117-1)/3) [false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 184117)^((184117-1)/67) ≠ 1 :=
      @power_ne_one 184117 2 ((184117-1)/67) [false,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 184117)^((184117-1)/229) ≠ 1 :=
      @power_ne_one 184117 2 ((184117-1)/229) [false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime67,h67,prime229,h229,True.intro⟩

theorem prime212999 : Nat.Prime 212999 := by
  apply prime_of_checked 212999 13 [2,281,379] (by decide +kernel)
  · exact @power_one 212999 13 (212999-1) [false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 212999)^((212999-1)/2) ≠ 1 :=
      @power_ne_one 212999 13 ((212999-1)/2) [true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (13 : ZMod 212999)^((212999-1)/281) ≠ 1 :=
      @power_ne_one 212999 13 ((212999-1)/281) [false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (13 : ZMod 212999)^((212999-1)/379) ≠ 1 :=
      @power_ne_one 212999 13 ((212999-1)/379) [false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime281,h281,prime379,h379,True.intro⟩

theorem prime217573 : Nat.Prime 217573 := by
  apply prime_of_checked 217573 2 [2,2,3,18131] (by decide +kernel)
  · exact @power_one 217573 2 (217573-1) [false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 217573)^((217573-1)/2) ≠ 1 :=
      @power_ne_one 217573 2 ((217573-1)/2) [false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 217573)^((217573-1)/3) ≠ 1 :=
      @power_ne_one 217573 2 ((217573-1)/3) [false,false,true,true,false,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18131 : (2 : ZMod 217573)^((217573-1)/18131) ≠ 1 :=
      @power_ne_one 217573 2 ((217573-1)/18131) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime18131,h18131,True.intro⟩

theorem prime224041 : Nat.Prime 224041 := by
  apply prime_of_checked 224041 28 [2,2,2,3,5,1867] (by decide +kernel)
  · exact @power_one 224041 28 (224041-1) [false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (28 : ZMod 224041)^((224041-1)/2) ≠ 1 :=
      @power_ne_one 224041 28 ((224041-1)/2) [false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (28 : ZMod 224041)^((224041-1)/3) ≠ 1 :=
      @power_ne_one 224041 28 ((224041-1)/3) [false,false,false,true,true,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (28 : ZMod 224041)^((224041-1)/5) ≠ 1 :=
      @power_ne_one 224041 28 ((224041-1)/5) [false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1867 : (28 : ZMod 224041)^((224041-1)/1867) ≠ 1 :=
      @power_ne_one 224041 28 ((224041-1)/1867) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime1867,h1867,True.intro⟩

theorem prime229409 : Nat.Prime 229409 := by
  apply prime_of_checked 229409 3 [2,2,2,2,2,67,107] (by decide +kernel)
  · exact @power_one 229409 3 (229409-1) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 229409)^((229409-1)/2) ≠ 1 :=
      @power_ne_one 229409 3 ((229409-1)/2) [false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 229409)^((229409-1)/67) ≠ 1 :=
      @power_ne_one 229409 3 ((229409-1)/67) [false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 229409)^((229409-1)/107) ≠ 1 :=
      @power_ne_one 229409 3 ((229409-1)/107) [false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime67,h67,prime107,h107,True.intro⟩

theorem prime242449 : Nat.Prime 242449 := by
  apply prime_of_checked 242449 17 [2,2,2,2,3,5051] (by decide +kernel)
  · exact @power_one 242449 17 (242449-1) [false,false,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 242449)^((242449-1)/2) ≠ 1 :=
      @power_ne_one 242449 17 ((242449-1)/2) [false,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 242449)^((242449-1)/3) ≠ 1 :=
      @power_ne_one 242449 17 ((242449-1)/3) [false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5051 : (17 : ZMod 242449)^((242449-1)/5051) ≠ 1 :=
      @power_ne_one 242449 17 ((242449-1)/5051) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5051,h5051,True.intro⟩

theorem prime247031 : Nat.Prime 247031 := by
  apply prime_of_checked 247031 7 [2,5,7,3529] (by decide +kernel)
  · exact @power_one 247031 7 (247031-1) [false,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 247031)^((247031-1)/2) ≠ 1 :=
      @power_ne_one 247031 7 ((247031-1)/2) [true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 247031)^((247031-1)/5) ≠ 1 :=
      @power_ne_one 247031 7 ((247031-1)/5) [false,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 247031)^((247031-1)/7) ≠ 1 :=
      @power_ne_one 247031 7 ((247031-1)/7) [false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3529 : (7 : ZMod 247031)^((247031-1)/3529) ≠ 1 :=
      @power_ne_one 247031 7 ((247031-1)/3529) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime3529,h3529,True.intro⟩

theorem prime253879 : Nat.Prime 253879 := by
  apply prime_of_checked 253879 6 [2,3,17,19,131] (by decide +kernel)
  · exact @power_one 253879 6 (253879-1) [false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 253879)^((253879-1)/2) ≠ 1 :=
      @power_ne_one 253879 6 ((253879-1)/2) [true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 253879)^((253879-1)/3) ≠ 1 :=
      @power_ne_one 253879 6 ((253879-1)/3) [false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 253879)^((253879-1)/17) ≠ 1 :=
      @power_ne_one 253879 6 ((253879-1)/17) [false,true,true,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 253879)^((253879-1)/19) ≠ 1 :=
      @power_ne_one 253879 6 ((253879-1)/19) [false,true,false,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (6 : ZMod 253879)^((253879-1)/131) ≠ 1 :=
      @power_ne_one 253879 6 ((253879-1)/131) [false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime19,h19,prime131,h131,True.intro⟩

theorem prime260329 : Nat.Prime 260329 := by
  apply prime_of_checked 260329 7 [2,2,2,3,10847] (by decide +kernel)
  · exact @power_one 260329 7 (260329-1) [false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 260329)^((260329-1)/2) ≠ 1 :=
      @power_ne_one 260329 7 ((260329-1)/2) [false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 260329)^((260329-1)/3) ≠ 1 :=
      @power_ne_one 260329 7 ((260329-1)/3) [false,false,false,true,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10847 : (7 : ZMod 260329)^((260329-1)/10847) ≠ 1 :=
      @power_ne_one 260329 7 ((260329-1)/10847) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime10847,h10847,True.intro⟩

theorem prime281249 : Nat.Prime 281249 := by
  apply prime_of_checked 281249 3 [2,2,2,2,2,11,17,47] (by decide +kernel)
  · exact @power_one 281249 3 (281249-1) [false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 281249)^((281249-1)/2) ≠ 1 :=
      @power_ne_one 281249 3 ((281249-1)/2) [false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 281249)^((281249-1)/11) ≠ 1 :=
      @power_ne_one 281249 3 ((281249-1)/11) [false,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 281249)^((281249-1)/17) ≠ 1 :=
      @power_ne_one 281249 3 ((281249-1)/17) [false,false,false,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 281249)^((281249-1)/47) ≠ 1 :=
      @power_ne_one 281249 3 ((281249-1)/47) [false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime17,h17,prime47,h47,True.intro⟩

theorem prime287849 : Nat.Prime 287849 := by
  apply prime_of_checked 287849 3 [2,2,2,11,3271] (by decide +kernel)
  · exact @power_one 287849 3 (287849-1) [false,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 287849)^((287849-1)/2) ≠ 1 :=
      @power_ne_one 287849 3 ((287849-1)/2) [false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 287849)^((287849-1)/11) ≠ 1 :=
      @power_ne_one 287849 3 ((287849-1)/11) [false,false,false,true,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3271 : (3 : ZMod 287849)^((287849-1)/3271) ≠ 1 :=
      @power_ne_one 287849 3 ((287849-1)/3271) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime3271,h3271,True.intro⟩

theorem prime296041 : Nat.Prime 296041 := by
  apply prime_of_checked 296041 31 [2,2,2,3,5,2467] (by decide +kernel)
  · exact @power_one 296041 31 (296041-1) [false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (31 : ZMod 296041)^((296041-1)/2) ≠ 1 :=
      @power_ne_one 296041 31 ((296041-1)/2) [false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (31 : ZMod 296041)^((296041-1)/3) ≠ 1 :=
      @power_ne_one 296041 31 ((296041-1)/3) [false,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (31 : ZMod 296041)^((296041-1)/5) ≠ 1 :=
      @power_ne_one 296041 31 ((296041-1)/5) [false,false,false,true,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2467 : (31 : ZMod 296041)^((296041-1)/2467) ≠ 1 :=
      @power_ne_one 296041 31 ((296041-1)/2467) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime2467,h2467,True.intro⟩

theorem prime307267 : Nat.Prime 307267 := by
  apply prime_of_checked 307267 2 [2,3,83,617] (by decide +kernel)
  · exact @power_one 307267 2 (307267-1) [false,true,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 307267)^((307267-1)/2) ≠ 1 :=
      @power_ne_one 307267 2 ((307267-1)/2) [true,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 307267)^((307267-1)/3) ≠ 1 :=
      @power_ne_one 307267 2 ((307267-1)/3) [false,true,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 307267)^((307267-1)/83) ≠ 1 :=
      @power_ne_one 307267 2 ((307267-1)/83) [false,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h617 : (2 : ZMod 307267)^((307267-1)/617) ≠ 1 :=
      @power_ne_one 307267 2 ((307267-1)/617) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime83,h83,prime617,h617,True.intro⟩

theorem prime312043 : Nat.Prime 312043 := by
  apply prime_of_checked 312043 3 [2,3,131,397] (by decide +kernel)
  · exact @power_one 312043 3 (312043-1) [false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 312043)^((312043-1)/2) ≠ 1 :=
      @power_ne_one 312043 3 ((312043-1)/2) [true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 312043)^((312043-1)/3) ≠ 1 :=
      @power_ne_one 312043 3 ((312043-1)/3) [false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 312043)^((312043-1)/131) ≠ 1 :=
      @power_ne_one 312043 3 ((312043-1)/131) [false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (3 : ZMod 312043)^((312043-1)/397) ≠ 1 :=
      @power_ne_one 312043 3 ((312043-1)/397) [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime131,h131,prime397,h397,True.intro⟩

theorem prime327583 : Nat.Prime 327583 := by
  apply prime_of_checked 327583 3 [2,3,3,18199] (by decide +kernel)
  · exact @power_one 327583 3 (327583-1) [false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 327583)^((327583-1)/2) ≠ 1 :=
      @power_ne_one 327583 3 ((327583-1)/2) [true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 327583)^((327583-1)/3) ≠ 1 :=
      @power_ne_one 327583 3 ((327583-1)/3) [false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18199 : (3 : ZMod 327583)^((327583-1)/18199) ≠ 1 :=
      @power_ne_one 327583 3 ((327583-1)/18199) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime18199,h18199,True.intro⟩

theorem prime331031 : Nat.Prime 331031 := by
  apply prime_of_checked 331031 7 [2,5,7,4729] (by decide +kernel)
  · exact @power_one 331031 7 (331031-1) [false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 331031)^((331031-1)/2) ≠ 1 :=
      @power_ne_one 331031 7 ((331031-1)/2) [true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 331031)^((331031-1)/5) ≠ 1 :=
      @power_ne_one 331031 7 ((331031-1)/5) [false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 331031)^((331031-1)/7) ≠ 1 :=
      @power_ne_one 331031 7 ((331031-1)/7) [false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4729 : (7 : ZMod 331031)^((331031-1)/4729) ≠ 1 :=
      @power_ne_one 331031 7 ((331031-1)/4729) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime4729,h4729,True.intro⟩

theorem prime341911 : Nat.Prime 341911 := by
  apply prime_of_checked 341911 15 [2,3,3,5,29,131] (by decide +kernel)
  · exact @power_one 341911 15 (341911-1) [false,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 341911)^((341911-1)/2) ≠ 1 :=
      @power_ne_one 341911 15 ((341911-1)/2) [true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 341911)^((341911-1)/3) ≠ 1 :=
      @power_ne_one 341911 15 ((341911-1)/3) [false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 341911)^((341911-1)/5) ≠ 1 :=
      @power_ne_one 341911 15 ((341911-1)/5) [false,true,true,true,true,false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (15 : ZMod 341911)^((341911-1)/29) ≠ 1 :=
      @power_ne_one 341911 15 ((341911-1)/29) [false,true,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (15 : ZMod 341911)^((341911-1)/131) ≠ 1 :=
      @power_ne_one 341911 15 ((341911-1)/131) [false,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime29,h29,prime131,h131,True.intro⟩

theorem prime363367 : Nat.Prime 363367 := by
  apply prime_of_checked 363367 3 [2,3,3,3,3,2243] (by decide +kernel)
  · exact @power_one 363367 3 (363367-1) [false,true,true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 363367)^((363367-1)/2) ≠ 1 :=
      @power_ne_one 363367 3 ((363367-1)/2) [true,true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 363367)^((363367-1)/3) ≠ 1 :=
      @power_ne_one 363367 3 ((363367-1)/3) [false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2243 : (3 : ZMod 363367)^((363367-1)/2243) ≠ 1 :=
      @power_ne_one 363367 3 ((363367-1)/2243) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime2243,h2243,True.intro⟩

theorem prime390199 : Nat.Prime 390199 := by
  apply prime_of_checked 390199 3 [2,3,65033] (by decide +kernel)
  · exact @power_one 390199 3 (390199-1) [false,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 390199)^((390199-1)/2) ≠ 1 :=
      @power_ne_one 390199 3 ((390199-1)/2) [true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 390199)^((390199-1)/3) ≠ 1 :=
      @power_ne_one 390199 3 ((390199-1)/3) [false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h65033 : (3 : ZMod 390199)^((390199-1)/65033) ≠ 1 :=
      @power_ne_one 390199 3 ((390199-1)/65033) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime65033,h65033,True.intro⟩

theorem prime394327 : Nat.Prime 394327 := by
  apply prime_of_checked 394327 3 [2,3,3,19,1153] (by decide +kernel)
  · exact @power_one 394327 3 (394327-1) [false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 394327)^((394327-1)/2) ≠ 1 :=
      @power_ne_one 394327 3 ((394327-1)/2) [true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 394327)^((394327-1)/3) ≠ 1 :=
      @power_ne_one 394327 3 ((394327-1)/3) [false,true,false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 394327)^((394327-1)/19) ≠ 1 :=
      @power_ne_one 394327 3 ((394327-1)/19) [false,true,false,false,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1153 : (3 : ZMod 394327)^((394327-1)/1153) ≠ 1 :=
      @power_ne_one 394327 3 ((394327-1)/1153) [false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime1153,h1153,True.intro⟩

theorem prime406073 : Nat.Prime 406073 := by
  apply prime_of_checked 406073 3 [2,2,2,193,263] (by decide +kernel)
  · exact @power_one 406073 3 (406073-1) [false,false,false,true,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 406073)^((406073-1)/2) ≠ 1 :=
      @power_ne_one 406073 3 ((406073-1)/2) [false,false,true,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (3 : ZMod 406073)^((406073-1)/193) ≠ 1 :=
      @power_ne_one 406073 3 ((406073-1)/193) [false,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (3 : ZMod 406073)^((406073-1)/263) ≠ 1 :=
      @power_ne_one 406073 3 ((406073-1)/263) [false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime193,h193,prime263,h263,True.intro⟩

theorem prime410741 : Nat.Prime 410741 := by
  apply prime_of_checked 410741 3 [2,2,5,11,1867] (by decide +kernel)
  · exact @power_one 410741 3 (410741-1) [false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 410741)^((410741-1)/2) ≠ 1 :=
      @power_ne_one 410741 3 ((410741-1)/2) [false,true,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 410741)^((410741-1)/5) ≠ 1 :=
      @power_ne_one 410741 3 ((410741-1)/5) [false,false,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 410741)^((410741-1)/11) ≠ 1 :=
      @power_ne_one 410741 3 ((410741-1)/11) [false,false,true,true,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1867 : (3 : ZMod 410741)^((410741-1)/1867) ≠ 1 :=
      @power_ne_one 410741 3 ((410741-1)/1867) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime1867,h1867,True.intro⟩

theorem prime439781 : Nat.Prime 439781 := by
  apply prime_of_checked 439781 2 [2,2,5,11,1999] (by decide +kernel)
  · exact @power_one 439781 2 (439781-1) [false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 439781)^((439781-1)/2) ≠ 1 :=
      @power_ne_one 439781 2 ((439781-1)/2) [false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 439781)^((439781-1)/5) ≠ 1 :=
      @power_ne_one 439781 2 ((439781-1)/5) [false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 439781)^((439781-1)/11) ≠ 1 :=
      @power_ne_one 439781 2 ((439781-1)/11) [false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1999 : (2 : ZMod 439781)^((439781-1)/1999) ≠ 1 :=
      @power_ne_one 439781 2 ((439781-1)/1999) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime1999,h1999,True.intro⟩

theorem prime554837 : Nat.Prime 554837 := by
  apply prime_of_checked 554837 2 [2,2,59,2351] (by decide +kernel)
  · exact @power_one 554837 2 (554837-1) [false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 554837)^((554837-1)/2) ≠ 1 :=
      @power_ne_one 554837 2 ((554837-1)/2) [false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 554837)^((554837-1)/59) ≠ 1 :=
      @power_ne_one 554837 2 ((554837-1)/59) [false,false,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2351 : (2 : ZMod 554837)^((554837-1)/2351) ≠ 1 :=
      @power_ne_one 554837 2 ((554837-1)/2351) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime59,h59,prime2351,h2351,True.intro⟩

theorem prime575699 : Nat.Prime 575699 := by
  apply prime_of_checked 575699 2 [2,287849] (by decide +kernel)
  · exact @power_one 575699 2 (575699-1) [false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 575699)^((575699-1)/2) ≠ 1 :=
      @power_ne_one 575699 2 ((575699-1)/2) [true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h287849 : (2 : ZMod 575699)^((575699-1)/287849) ≠ 1 :=
      @power_ne_one 575699 2 ((575699-1)/287849) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime287849,h287849,True.intro⟩

theorem prime596983 : Nat.Prime 596983 := by
  apply prime_of_checked 596983 6 [2,3,99497] (by decide +kernel)
  · exact @power_one 596983 6 (596983-1) [false,true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 596983)^((596983-1)/2) ≠ 1 :=
      @power_ne_one 596983 6 ((596983-1)/2) [true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 596983)^((596983-1)/3) ≠ 1 :=
      @power_ne_one 596983 6 ((596983-1)/3) [false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h99497 : (6 : ZMod 596983)^((596983-1)/99497) ≠ 1 :=
      @power_ne_one 596983 6 ((596983-1)/99497) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime99497,h99497,True.intro⟩

theorem prime811777 : Nat.Prime 811777 := by
  apply prime_of_checked 811777 5 [2,2,2,2,2,2,2,2,3,7,151] (by decide +kernel)
  · exact @power_one 811777 5 (811777-1) [false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 811777)^((811777-1)/2) ≠ 1 :=
      @power_ne_one 811777 5 ((811777-1)/2) [false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 811777)^((811777-1)/3) ≠ 1 :=
      @power_ne_one 811777 5 ((811777-1)/3) [false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 811777)^((811777-1)/7) ≠ 1 :=
      @power_ne_one 811777 5 ((811777-1)/7) [false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (5 : ZMod 811777)^((811777-1)/151) ≠ 1 :=
      @power_ne_one 811777 5 ((811777-1)/151) [false,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime151,h151,True.intro⟩

theorem prime833309 : Nat.Prime 833309 := by
  apply prime_of_checked 833309 2 [2,2,7,29761] (by decide +kernel)
  · exact @power_one 833309 2 (833309-1) [false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 833309)^((833309-1)/2) ≠ 1 :=
      @power_ne_one 833309 2 ((833309-1)/2) [false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 833309)^((833309-1)/7) ≠ 1 :=
      @power_ne_one 833309 2 ((833309-1)/7) [false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29761 : (2 : ZMod 833309)^((833309-1)/29761) ≠ 1 :=
      @power_ne_one 833309 2 ((833309-1)/29761) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime29761,h29761,True.intro⟩

end A154258.ThreePrime327583
