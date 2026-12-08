import Mathlib
import ThreePrime91079C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime8286136043 : Nat.Prime 8286136043 := by
  apply prime_of_checked 8286136043 2 [2,79,52443899] (by decide +kernel)
  · exact @power_one 8286136043 2 (8286136043-1) [false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8286136043)^((8286136043-1)/2) ≠ 1 :=
      @power_ne_one 8286136043 2 ((8286136043-1)/2) [true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 8286136043)^((8286136043-1)/79) ≠ 1 :=
      @power_ne_one 8286136043 2 ((8286136043-1)/79) [false,true,true,false,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h52443899 : (2 : ZMod 8286136043)^((8286136043-1)/52443899) ≠ 1 :=
      @power_ne_one 8286136043 2 ((8286136043-1)/52443899) [false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime79,h79,prime52443899,h52443899,True.intro⟩

theorem prime8286156799 : Nat.Prime 8286156799 := by
  apply prime_of_checked 8286156799 6 [2,3,283,4879951] (by decide +kernel)
  · exact @power_one 8286156799 6 (8286156799-1) [false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 8286156799)^((8286156799-1)/2) ≠ 1 :=
      @power_ne_one 8286156799 6 ((8286156799-1)/2) [true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 8286156799)^((8286156799-1)/3) ≠ 1 :=
      @power_ne_one 8286156799 6 ((8286156799-1)/3) [false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (6 : ZMod 8286156799)^((8286156799-1)/283) ≠ 1 :=
      @power_ne_one 8286156799 6 ((8286156799-1)/283) [false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4879951 : (6 : ZMod 8286156799)^((8286156799-1)/4879951) ≠ 1 :=
      @power_ne_one 8286156799 6 ((8286156799-1)/4879951) [false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime283,h283,prime4879951,h4879951,True.intro⟩

theorem prime8287360919 : Nat.Prime 8287360919 := by
  apply prime_of_checked 8287360919 13 [2,67,61845977] (by decide +kernel)
  · exact @power_one 8287360919 13 (8287360919-1) [false,true,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 8287360919)^((8287360919-1)/2) ≠ 1 :=
      @power_ne_one 8287360919 13 ((8287360919-1)/2) [true,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (13 : ZMod 8287360919)^((8287360919-1)/67) ≠ 1 :=
      @power_ne_one 8287360919 13 ((8287360919-1)/67) [false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61845977 : (13 : ZMod 8287360919)^((8287360919-1)/61845977) ≠ 1 :=
      @power_ne_one 8287360919 13 ((8287360919-1)/61845977) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime67,h67,prime61845977,h61845977,True.intro⟩

theorem prime8288585803 : Nat.Prime 8288585803 := by
  apply prime_of_checked 8288585803 3 [2,3,3,7,19,3462233] (by decide +kernel)
  · exact @power_one 8288585803 3 (8288585803-1) [false,true,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8288585803)^((8288585803-1)/2) ≠ 1 :=
      @power_ne_one 8288585803 3 ((8288585803-1)/2) [true,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8288585803)^((8288585803-1)/3) ≠ 1 :=
      @power_ne_one 8288585803 3 ((8288585803-1)/3) [false,true,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 8288585803)^((8288585803-1)/7) ≠ 1 :=
      @power_ne_one 8288585803 3 ((8288585803-1)/7) [false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 8288585803)^((8288585803-1)/19) ≠ 1 :=
      @power_ne_one 8288585803 3 ((8288585803-1)/19) [false,true,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3462233 : (3 : ZMod 8288585803)^((8288585803-1)/3462233) ≠ 1 :=
      @power_ne_one 8288585803 3 ((8288585803-1)/3462233) [false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime19,h19,prime3462233,h3462233,True.intro⟩

theorem prime8288678539 : Nat.Prime 8288678539 := by
  apply prime_of_checked 8288678539 2 [2,3,3,3,7,43,509947] (by decide +kernel)
  · exact @power_one 8288678539 2 (8288678539-1) [false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8288678539)^((8288678539-1)/2) ≠ 1 :=
      @power_ne_one 8288678539 2 ((8288678539-1)/2) [true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8288678539)^((8288678539-1)/3) ≠ 1 :=
      @power_ne_one 8288678539 2 ((8288678539-1)/3) [false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 8288678539)^((8288678539-1)/7) ≠ 1 :=
      @power_ne_one 8288678539 2 ((8288678539-1)/7) [false,true,true,false,false,true,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 8288678539)^((8288678539-1)/43) ≠ 1 :=
      @power_ne_one 8288678539 2 ((8288678539-1)/43) [false,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h509947 : (2 : ZMod 8288678539)^((8288678539-1)/509947) ≠ 1 :=
      @power_ne_one 8288678539 2 ((8288678539-1)/509947) [false,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime43,h43,prime509947,h509947,True.intro⟩

theorem prime8288707157 : Nat.Prime 8288707157 := by
  apply prime_of_checked 8288707157 2 [2,2,23,90094643] (by decide +kernel)
  · exact @power_one 8288707157 2 (8288707157-1) [false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8288707157)^((8288707157-1)/2) ≠ 1 :=
      @power_ne_one 8288707157 2 ((8288707157-1)/2) [false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 8288707157)^((8288707157-1)/23) ≠ 1 :=
      @power_ne_one 8288707157 2 ((8288707157-1)/23) [false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h90094643 : (2 : ZMod 8288707157)^((8288707157-1)/90094643) ≠ 1 :=
      @power_ne_one 8288707157 2 ((8288707157-1)/90094643) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23,h23,prime90094643,h90094643,True.intro⟩

theorem prime8289309257 : Nat.Prime 8289309257 := by
  apply prime_of_checked 8289309257 3 [2,2,2,15569,66553] (by decide +kernel)
  · exact @power_one 8289309257 3 (8289309257-1) [false,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8289309257)^((8289309257-1)/2) ≠ 1 :=
      @power_ne_one 8289309257 3 ((8289309257-1)/2) [false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15569 : (3 : ZMod 8289309257)^((8289309257-1)/15569) ≠ 1 :=
      @power_ne_one 8289309257 3 ((8289309257-1)/15569) [false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h66553 : (3 : ZMod 8289309257)^((8289309257-1)/66553) ≠ 1 :=
      @power_ne_one 8289309257 3 ((8289309257-1)/66553) [false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime15569,h15569,prime66553,h66553,True.intro⟩

theorem prime8289681377 : Nat.Prime 8289681377 := by
  apply prime_of_checked 8289681377 3 [2,2,2,2,2,61,4246763] (by decide +kernel)
  · exact @power_one 8289681377 3 (8289681377-1) [false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8289681377)^((8289681377-1)/2) ≠ 1 :=
      @power_ne_one 8289681377 3 ((8289681377-1)/2) [false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 8289681377)^((8289681377-1)/61) ≠ 1 :=
      @power_ne_one 8289681377 3 ((8289681377-1)/61) [false,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4246763 : (3 : ZMod 8289681377)^((8289681377-1)/4246763) ≠ 1 :=
      @power_ne_one 8289681377 3 ((8289681377-1)/4246763) [false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime61,h61,prime4246763,h4246763,True.intro⟩

theorem prime8291717561 : Nat.Prime 8291717561 := by
  apply prime_of_checked 8291717561 3 [2,2,2,5,7,31,955267] (by decide +kernel)
  · exact @power_one 8291717561 3 (8291717561-1) [false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8291717561)^((8291717561-1)/2) ≠ 1 :=
      @power_ne_one 8291717561 3 ((8291717561-1)/2) [false,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8291717561)^((8291717561-1)/5) ≠ 1 :=
      @power_ne_one 8291717561 3 ((8291717561-1)/5) [false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 8291717561)^((8291717561-1)/7) ≠ 1 :=
      @power_ne_one 8291717561 3 ((8291717561-1)/7) [false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 8291717561)^((8291717561-1)/31) ≠ 1 :=
      @power_ne_one 8291717561 3 ((8291717561-1)/31) [false,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h955267 : (3 : ZMod 8291717561)^((8291717561-1)/955267) ≠ 1 :=
      @power_ne_one 8291717561 3 ((8291717561-1)/955267) [false,false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime31,h31,prime955267,h955267,True.intro⟩

theorem prime8291851753 : Nat.Prime 8291851753 := by
  apply prime_of_checked 8291851753 5 [2,2,2,3,2269,152267] (by decide +kernel)
  · exact @power_one 8291851753 5 (8291851753-1) [false,false,false,true,false,true,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8291851753)^((8291851753-1)/2) ≠ 1 :=
      @power_ne_one 8291851753 5 ((8291851753-1)/2) [false,false,true,false,true,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 8291851753)^((8291851753-1)/3) ≠ 1 :=
      @power_ne_one 8291851753 5 ((8291851753-1)/3) [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2269 : (5 : ZMod 8291851753)^((8291851753-1)/2269) ≠ 1 :=
      @power_ne_one 8291851753 5 ((8291851753-1)/2269) [false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h152267 : (5 : ZMod 8291851753)^((8291851753-1)/152267) ≠ 1 :=
      @power_ne_one 8291851753 5 ((8291851753-1)/152267) [false,false,false,true,true,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2269,h2269,prime152267,h152267,True.intro⟩

theorem prime8291859689 : Nat.Prime 8291859689 := by
  apply prime_of_checked 8291859689 3 [2,2,2,7,773,191551] (by decide +kernel)
  · exact @power_one 8291859689 3 (8291859689-1) [false,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8291859689)^((8291859689-1)/2) ≠ 1 :=
      @power_ne_one 8291859689 3 ((8291859689-1)/2) [false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 8291859689)^((8291859689-1)/7) ≠ 1 :=
      @power_ne_one 8291859689 3 ((8291859689-1)/7) [false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h773 : (3 : ZMod 8291859689)^((8291859689-1)/773) ≠ 1 :=
      @power_ne_one 8291859689 3 ((8291859689-1)/773) [false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191551 : (3 : ZMod 8291859689)^((8291859689-1)/191551) ≠ 1 :=
      @power_ne_one 8291859689 3 ((8291859689-1)/191551) [false,false,false,true,true,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime773,h773,prime191551,h191551,True.intro⟩

theorem prime8292831259 : Nat.Prime 8292831259 := by
  apply prime_of_checked 8292831259 2 [2,3,59,2833,8269] (by decide +kernel)
  · exact @power_one 8292831259 2 (8292831259-1) [false,true,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8292831259)^((8292831259-1)/2) ≠ 1 :=
      @power_ne_one 8292831259 2 ((8292831259-1)/2) [true,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8292831259)^((8292831259-1)/3) ≠ 1 :=
      @power_ne_one 8292831259 2 ((8292831259-1)/3) [false,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 8292831259)^((8292831259-1)/59) ≠ 1 :=
      @power_ne_one 8292831259 2 ((8292831259-1)/59) [false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2833 : (2 : ZMod 8292831259)^((8292831259-1)/2833) ≠ 1 :=
      @power_ne_one 8292831259 2 ((8292831259-1)/2833) [false,true,false,true,true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8269 : (2 : ZMod 8292831259)^((8292831259-1)/8269) ≠ 1 :=
      @power_ne_one 8292831259 2 ((8292831259-1)/8269) [false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime59,h59,prime2833,h2833,prime8269,h8269,True.intro⟩

theorem prime8292833249 : Nat.Prime 8292833249 := by
  apply prime_of_checked 8292833249 3 [2,2,2,2,2,7,37021577] (by decide +kernel)
  · exact @power_one 8292833249 3 (8292833249-1) [false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8292833249)^((8292833249-1)/2) ≠ 1 :=
      @power_ne_one 8292833249 3 ((8292833249-1)/2) [false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 8292833249)^((8292833249-1)/7) ≠ 1 :=
      @power_ne_one 8292833249 3 ((8292833249-1)/7) [false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37021577 : (3 : ZMod 8292833249)^((8292833249-1)/37021577) ≠ 1 :=
      @power_ne_one 8292833249 3 ((8292833249-1)/37021577) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime37021577,h37021577,True.intro⟩

theorem prime8292833827 : Nat.Prime 8292833827 := by
  apply prime_of_checked 8292833827 3 [2,3,1297,1065643] (by decide +kernel)
  · exact @power_one 8292833827 3 (8292833827-1) [false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8292833827)^((8292833827-1)/2) ≠ 1 :=
      @power_ne_one 8292833827 3 ((8292833827-1)/2) [true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8292833827)^((8292833827-1)/3) ≠ 1 :=
      @power_ne_one 8292833827 3 ((8292833827-1)/3) [false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1297 : (3 : ZMod 8292833827)^((8292833827-1)/1297) ≠ 1 :=
      @power_ne_one 8292833827 3 ((8292833827-1)/1297) [false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1065643 : (3 : ZMod 8292833827)^((8292833827-1)/1065643) ≠ 1 :=
      @power_ne_one 8292833827 3 ((8292833827-1)/1065643) [false,true,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1297,h1297,prime1065643,h1065643,True.intro⟩

theorem prime8293578043 : Nat.Prime 8293578043 := by
  apply prime_of_checked 8293578043 5 [2,3,137,229,44059] (by decide +kernel)
  · exact @power_one 8293578043 5 (8293578043-1) [false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8293578043)^((8293578043-1)/2) ≠ 1 :=
      @power_ne_one 8293578043 5 ((8293578043-1)/2) [true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 8293578043)^((8293578043-1)/3) ≠ 1 :=
      @power_ne_one 8293578043 5 ((8293578043-1)/3) [false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (5 : ZMod 8293578043)^((8293578043-1)/137) ≠ 1 :=
      @power_ne_one 8293578043 5 ((8293578043-1)/137) [false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (5 : ZMod 8293578043)^((8293578043-1)/229) ≠ 1 :=
      @power_ne_one 8293578043 5 ((8293578043-1)/229) [false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h44059 : (5 : ZMod 8293578043)^((8293578043-1)/44059) ≠ 1 :=
      @power_ne_one 8293578043 5 ((8293578043-1)/44059) [false,true,true,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime137,h137,prime229,h229,prime44059,h44059,True.intro⟩

theorem prime8294017247 : Nat.Prime 8294017247 := by
  apply prime_of_checked 8294017247 5 [2,43,96442061] (by decide +kernel)
  · exact @power_one 8294017247 5 (8294017247-1) [false,true,true,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8294017247)^((8294017247-1)/2) ≠ 1 :=
      @power_ne_one 8294017247 5 ((8294017247-1)/2) [true,true,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 8294017247)^((8294017247-1)/43) ≠ 1 :=
      @power_ne_one 8294017247 5 ((8294017247-1)/43) [false,true,false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h96442061 : (5 : ZMod 8294017247)^((8294017247-1)/96442061) ≠ 1 :=
      @power_ne_one 8294017247 5 ((8294017247-1)/96442061) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime96442061,h96442061,True.intro⟩

theorem prime8294036819 : Nat.Prime 8294036819 := by
  apply prime_of_checked 8294036819 2 [2,317,13082077] (by decide +kernel)
  · exact @power_one 8294036819 2 (8294036819-1) [false,true,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8294036819)^((8294036819-1)/2) ≠ 1 :=
      @power_ne_one 8294036819 2 ((8294036819-1)/2) [true,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h317 : (2 : ZMod 8294036819)^((8294036819-1)/317) ≠ 1 :=
      @power_ne_one 8294036819 2 ((8294036819-1)/317) [false,true,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13082077 : (2 : ZMod 8294036819)^((8294036819-1)/13082077) ≠ 1 :=
      @power_ne_one 8294036819 2 ((8294036819-1)/13082077) [false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime317,h317,prime13082077,h13082077,True.intro⟩

theorem prime8294363731 : Nat.Prime 8294363731 := by
  apply prime_of_checked 8294363731 2 [2,3,3,5,23,4006939] (by decide +kernel)
  · exact @power_one 8294363731 2 (8294363731-1) [false,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8294363731)^((8294363731-1)/2) ≠ 1 :=
      @power_ne_one 8294363731 2 ((8294363731-1)/2) [true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8294363731)^((8294363731-1)/3) ≠ 1 :=
      @power_ne_one 8294363731 2 ((8294363731-1)/3) [false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 8294363731)^((8294363731-1)/5) ≠ 1 :=
      @power_ne_one 8294363731 2 ((8294363731-1)/5) [false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 8294363731)^((8294363731-1)/23) ≠ 1 :=
      @power_ne_one 8294363731 2 ((8294363731-1)/23) [false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4006939 : (2 : ZMod 8294363731)^((8294363731-1)/4006939) ≠ 1 :=
      @power_ne_one 8294363731 2 ((8294363731-1)/4006939) [false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime23,h23,prime4006939,h4006939,True.intro⟩

theorem prime8294409931 : Nat.Prime 8294409931 := by
  apply prime_of_checked 8294409931 10 [2,3,5,191,853,1697] (by decide +kernel)
  · exact @power_one 8294409931 10 (8294409931-1) [false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 8294409931)^((8294409931-1)/2) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/2) [true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 8294409931)^((8294409931-1)/3) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/3) [false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 8294409931)^((8294409931-1)/5) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/5) [false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (10 : ZMod 8294409931)^((8294409931-1)/191) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/191) [false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h853 : (10 : ZMod 8294409931)^((8294409931-1)/853) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/853) [false,true,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1697 : (10 : ZMod 8294409931)^((8294409931-1)/1697) ≠ 1 :=
      @power_ne_one 8294409931 10 ((8294409931-1)/1697) [false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime191,h191,prime853,h853,prime1697,h1697,True.intro⟩

theorem prime8294551763 : Nat.Prime 8294551763 := by
  apply prime_of_checked 8294551763 6 [2,7,179,563,5879] (by decide +kernel)
  · exact @power_one 8294551763 6 (8294551763-1) [false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 8294551763)^((8294551763-1)/2) ≠ 1 :=
      @power_ne_one 8294551763 6 ((8294551763-1)/2) [true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 8294551763)^((8294551763-1)/7) ≠ 1 :=
      @power_ne_one 8294551763 6 ((8294551763-1)/7) [false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (6 : ZMod 8294551763)^((8294551763-1)/179) ≠ 1 :=
      @power_ne_one 8294551763 6 ((8294551763-1)/179) [false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (6 : ZMod 8294551763)^((8294551763-1)/563) ≠ 1 :=
      @power_ne_one 8294551763 6 ((8294551763-1)/563) [false,true,true,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5879 : (6 : ZMod 8294551763)^((8294551763-1)/5879) ≠ 1 :=
      @power_ne_one 8294551763 6 ((8294551763-1)/5879) [false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime179,h179,prime563,h563,prime5879,h5879,True.intro⟩

theorem prime8294849279 : Nat.Prime 8294849279 := by
  apply prime_of_checked 8294849279 13 [2,4147424639] (by decide +kernel)
  · exact @power_one 8294849279 13 (8294849279-1) [false,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 8294849279)^((8294849279-1)/2) ≠ 1 :=
      @power_ne_one 8294849279 13 ((8294849279-1)/2) [true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4147424639 : (13 : ZMod 8294849279)^((8294849279-1)/4147424639) ≠ 1 :=
      @power_ne_one 8294849279 13 ((8294849279-1)/4147424639) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime4147424639,h4147424639,True.intro⟩

theorem prime8294870011 : Nat.Prime 8294870011 := by
  apply prime_of_checked 8294870011 15 [2,3,5,7,17,67,34679] (by decide +kernel)
  · exact @power_one 8294870011 15 (8294870011-1) [false,true,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 8294870011)^((8294870011-1)/2) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/2) [true,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 8294870011)^((8294870011-1)/3) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/3) [false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 8294870011)^((8294870011-1)/5) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/5) [false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 8294870011)^((8294870011-1)/7) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/7) [false,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (15 : ZMod 8294870011)^((8294870011-1)/17) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/17) [false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (15 : ZMod 8294870011)^((8294870011-1)/67) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/67) [false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h34679 : (15 : ZMod 8294870011)^((8294870011-1)/34679) ≠ 1 :=
      @power_ne_one 8294870011 15 ((8294870011-1)/34679) [false,true,true,false,true,false,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime17,h17,prime67,h67,prime34679,h34679,True.intro⟩

theorem prime8294994457 : Nat.Prime 8294994457 := by
  apply prime_of_checked 8294994457 5 [2,2,2,3,7,49374967] (by decide +kernel)
  · exact @power_one 8294994457 5 (8294994457-1) [false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8294994457)^((8294994457-1)/2) ≠ 1 :=
      @power_ne_one 8294994457 5 ((8294994457-1)/2) [false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 8294994457)^((8294994457-1)/3) ≠ 1 :=
      @power_ne_one 8294994457 5 ((8294994457-1)/3) [false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 8294994457)^((8294994457-1)/7) ≠ 1 :=
      @power_ne_one 8294994457 5 ((8294994457-1)/7) [false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h49374967 : (5 : ZMod 8294994457)^((8294994457-1)/49374967) ≠ 1 :=
      @power_ne_one 8294994457 5 ((8294994457-1)/49374967) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime49374967,h49374967,True.intro⟩

theorem prime8295005387 : Nat.Prime 8295005387 := by
  apply prime_of_checked 8295005387 2 [2,43,1567,61553] (by decide +kernel)
  · exact @power_one 8295005387 2 (8295005387-1) [false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295005387)^((8295005387-1)/2) ≠ 1 :=
      @power_ne_one 8295005387 2 ((8295005387-1)/2) [true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 8295005387)^((8295005387-1)/43) ≠ 1 :=
      @power_ne_one 8295005387 2 ((8295005387-1)/43) [false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1567 : (2 : ZMod 8295005387)^((8295005387-1)/1567) ≠ 1 :=
      @power_ne_one 8295005387 2 ((8295005387-1)/1567) [false,true,true,false,true,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61553 : (2 : ZMod 8295005387)^((8295005387-1)/61553) ≠ 1 :=
      @power_ne_one 8295005387 2 ((8295005387-1)/61553) [false,true,false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime1567,h1567,prime61553,h61553,True.intro⟩

theorem prime8295011911 : Nat.Prime 8295011911 := by
  apply prime_of_checked 8295011911 6 [2,3,3,5,167,317,1741] (by decide +kernel)
  · exact @power_one 8295011911 6 (8295011911-1) [false,true,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 8295011911)^((8295011911-1)/2) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/2) [true,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 8295011911)^((8295011911-1)/3) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/3) [false,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 8295011911)^((8295011911-1)/5) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/5) [false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (6 : ZMod 8295011911)^((8295011911-1)/167) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/167) [false,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (6 : ZMod 8295011911)^((8295011911-1)/317) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/317) [false,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (6 : ZMod 8295011911)^((8295011911-1)/1741) ≠ 1 :=
      @power_ne_one 8295011911 6 ((8295011911-1)/1741) [false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime167,h167,prime317,h317,prime1741,h1741,True.intro⟩

theorem prime8295012149 : Nat.Prime 8295012149 := by
  apply prime_of_checked 8295012149 2 [2,2,853,1259,1931] (by decide +kernel)
  · exact @power_one 8295012149 2 (8295012149-1) [false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295012149)^((8295012149-1)/2) ≠ 1 :=
      @power_ne_one 8295012149 2 ((8295012149-1)/2) [false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (2 : ZMod 8295012149)^((8295012149-1)/853) ≠ 1 :=
      @power_ne_one 8295012149 2 ((8295012149-1)/853) [false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1259 : (2 : ZMod 8295012149)^((8295012149-1)/1259) ≠ 1 :=
      @power_ne_one 8295012149 2 ((8295012149-1)/1259) [false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1931 : (2 : ZMod 8295012149)^((8295012149-1)/1931) ≠ 1 :=
      @power_ne_one 8295012149 2 ((8295012149-1)/1931) [false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime853,h853,prime1259,h1259,prime1931,h1931,True.intro⟩

theorem prime8295045697 : Nat.Prime 8295045697 := by
  apply prime_of_checked 8295045697 15 [2,2,2,2,2,2,3,3,7,2057303] (by decide +kernel)
  · exact @power_one 8295045697 15 (8295045697-1) [false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 8295045697)^((8295045697-1)/2) ≠ 1 :=
      @power_ne_one 8295045697 15 ((8295045697-1)/2) [false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 8295045697)^((8295045697-1)/3) ≠ 1 :=
      @power_ne_one 8295045697 15 ((8295045697-1)/3) [false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 8295045697)^((8295045697-1)/7) ≠ 1 :=
      @power_ne_one 8295045697 15 ((8295045697-1)/7) [false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2057303 : (15 : ZMod 8295045697)^((8295045697-1)/2057303) ≠ 1 :=
      @power_ne_one 8295045697 15 ((8295045697-1)/2057303) [false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime2057303,h2057303,True.intro⟩

theorem prime8295045721 : Nat.Prime 8295045721 := by
  apply prime_of_checked 8295045721 29 [2,2,2,3,5,13,31,43,3989] (by decide +kernel)
  · exact @power_one 8295045721 29 (8295045721-1) [false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (29 : ZMod 8295045721)^((8295045721-1)/2) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/2) [false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (29 : ZMod 8295045721)^((8295045721-1)/3) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/3) [false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (29 : ZMod 8295045721)^((8295045721-1)/5) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/5) [false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (29 : ZMod 8295045721)^((8295045721-1)/13) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/13) [false,false,false,true,true,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (29 : ZMod 8295045721)^((8295045721-1)/31) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/31) [false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (29 : ZMod 8295045721)^((8295045721-1)/43) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/43) [false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3989 : (29 : ZMod 8295045721)^((8295045721-1)/3989) ≠ 1 :=
      @power_ne_one 8295045721 29 ((8295045721-1)/3989) [false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime13,h13,prime31,h31,prime43,h43,prime3989,h3989,True.intro⟩

theorem prime8295184801 : Nat.Prime 8295184801 := by
  apply prime_of_checked 8295184801 11 [2,2,2,2,2,3,3,5,5,7,164587] (by decide +kernel)
  · exact @power_one 8295184801 11 (8295184801-1) [false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295184801)^((8295184801-1)/2) ≠ 1 :=
      @power_ne_one 8295184801 11 ((8295184801-1)/2) [false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8295184801)^((8295184801-1)/3) ≠ 1 :=
      @power_ne_one 8295184801 11 ((8295184801-1)/3) [false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295184801)^((8295184801-1)/5) ≠ 1 :=
      @power_ne_one 8295184801 11 ((8295184801-1)/5) [false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 8295184801)^((8295184801-1)/7) ≠ 1 :=
      @power_ne_one 8295184801 11 ((8295184801-1)/7) [false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h164587 : (11 : ZMod 8295184801)^((8295184801-1)/164587) ≠ 1 :=
      @power_ne_one 8295184801 11 ((8295184801-1)/164587) [false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime7,h7,prime164587,h164587,True.intro⟩

theorem prime8295187841 : Nat.Prime 8295187841 := by
  apply prime_of_checked 8295187841 3 [2,2,2,2,2,2,2,5,29,107,4177] (by decide +kernel)
  · exact @power_one 8295187841 3 (8295187841-1) [false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8295187841)^((8295187841-1)/2) ≠ 1 :=
      @power_ne_one 8295187841 3 ((8295187841-1)/2) [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8295187841)^((8295187841-1)/5) ≠ 1 :=
      @power_ne_one 8295187841 3 ((8295187841-1)/5) [false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 8295187841)^((8295187841-1)/29) ≠ 1 :=
      @power_ne_one 8295187841 3 ((8295187841-1)/29) [false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 8295187841)^((8295187841-1)/107) ≠ 1 :=
      @power_ne_one 8295187841 3 ((8295187841-1)/107) [false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4177 : (3 : ZMod 8295187841)^((8295187841-1)/4177) ≠ 1 :=
      @power_ne_one 8295187841 3 ((8295187841-1)/4177) [false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime29,h29,prime107,h107,prime4177,h4177,True.intro⟩

theorem prime8295242107 : Nat.Prime 8295242107 := by
  apply prime_of_checked 8295242107 2 [2,3,17,53,1534451] (by decide +kernel)
  · exact @power_one 8295242107 2 (8295242107-1) [false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295242107)^((8295242107-1)/2) ≠ 1 :=
      @power_ne_one 8295242107 2 ((8295242107-1)/2) [true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295242107)^((8295242107-1)/3) ≠ 1 :=
      @power_ne_one 8295242107 2 ((8295242107-1)/3) [false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 8295242107)^((8295242107-1)/17) ≠ 1 :=
      @power_ne_one 8295242107 2 ((8295242107-1)/17) [false,true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 8295242107)^((8295242107-1)/53) ≠ 1 :=
      @power_ne_one 8295242107 2 ((8295242107-1)/53) [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1534451 : (2 : ZMod 8295242107)^((8295242107-1)/1534451) ≠ 1 :=
      @power_ne_one 8295242107 2 ((8295242107-1)/1534451) [false,true,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime53,h53,prime1534451,h1534451,True.intro⟩

theorem prime8295327379 : Nat.Prime 8295327379 := by
  apply prime_of_checked 8295327379 2 [2,3,3,13,17,41,181,281] (by decide +kernel)
  · exact @power_one 8295327379 2 (8295327379-1) [false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295327379)^((8295327379-1)/2) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/2) [true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295327379)^((8295327379-1)/3) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/3) [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 8295327379)^((8295327379-1)/13) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/13) [false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 8295327379)^((8295327379-1)/17) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/17) [false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 8295327379)^((8295327379-1)/41) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/41) [false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 8295327379)^((8295327379-1)/181) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/181) [false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 8295327379)^((8295327379-1)/281) ≠ 1 :=
      @power_ne_one 8295327379 2 ((8295327379-1)/281) [false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime17,h17,prime41,h41,prime181,h181,prime281,h281,True.intro⟩

theorem prime8295329921 : Nat.Prime 8295329921 := by
  apply prime_of_checked 8295329921 11 [2,2,2,2,2,2,2,5,41,316133] (by decide +kernel)
  · exact @power_one 8295329921 11 (8295329921-1) [false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295329921)^((8295329921-1)/2) ≠ 1 :=
      @power_ne_one 8295329921 11 ((8295329921-1)/2) [false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295329921)^((8295329921-1)/5) ≠ 1 :=
      @power_ne_one 8295329921 11 ((8295329921-1)/5) [false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (11 : ZMod 8295329921)^((8295329921-1)/41) ≠ 1 :=
      @power_ne_one 8295329921 11 ((8295329921-1)/41) [false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h316133 : (11 : ZMod 8295329921)^((8295329921-1)/316133) ≠ 1 :=
      @power_ne_one 8295329921 11 ((8295329921-1)/316133) [false,false,false,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime41,h41,prime316133,h316133,True.intro⟩

theorem prime8295329963 : Nat.Prime 8295329963 := by
  apply prime_of_checked 8295329963 2 [2,17,2617,93229] (by decide +kernel)
  · exact @power_one 8295329963 2 (8295329963-1) [false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295329963)^((8295329963-1)/2) ≠ 1 :=
      @power_ne_one 8295329963 2 ((8295329963-1)/2) [true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 8295329963)^((8295329963-1)/17) ≠ 1 :=
      @power_ne_one 8295329963 2 ((8295329963-1)/17) [false,true,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2617 : (2 : ZMod 8295329963)^((8295329963-1)/2617) ≠ 1 :=
      @power_ne_one 8295329963 2 ((8295329963-1)/2617) [false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h93229 : (2 : ZMod 8295329963)^((8295329963-1)/93229) ≠ 1 :=
      @power_ne_one 8295329963 2 ((8295329963-1)/93229) [false,true,false,false,true,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime2617,h2617,prime93229,h93229,True.intro⟩

theorem prime8295337891 : Nat.Prime 8295337891 := by
  apply prime_of_checked 8295337891 11 [2,3,3,5,7,7,83,131,173] (by decide +kernel)
  · exact @power_one 8295337891 11 (8295337891-1) [false,true,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295337891)^((8295337891-1)/2) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/2) [true,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8295337891)^((8295337891-1)/3) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/3) [false,true,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295337891)^((8295337891-1)/5) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/5) [false,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 8295337891)^((8295337891-1)/7) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/7) [false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (11 : ZMod 8295337891)^((8295337891-1)/83) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/83) [false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (11 : ZMod 8295337891)^((8295337891-1)/131) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/131) [false,true,true,false,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (11 : ZMod 8295337891)^((8295337891-1)/173) ≠ 1 :=
      @power_ne_one 8295337891 11 ((8295337891-1)/173) [false,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime83,h83,prime131,h131,prime173,h173,True.intro⟩

theorem prime8295355531 : Nat.Prime 8295355531 := by
  apply prime_of_checked 8295355531 11 [2,3,3,3,5,7,7,7,11,17,479] (by decide +kernel)
  · exact @power_one 8295355531 11 (8295355531-1) [false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295355531)^((8295355531-1)/2) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/2) [true,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8295355531)^((8295355531-1)/3) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/3) [false,true,true,true,false,true,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295355531)^((8295355531-1)/5) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/5) [false,true,false,false,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 8295355531)^((8295355531-1)/7) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/7) [false,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 8295355531)^((8295355531-1)/11) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/11) [false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 8295355531)^((8295355531-1)/17) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/17) [false,true,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (11 : ZMod 8295355531)^((8295355531-1)/479) ≠ 1 :=
      @power_ne_one 8295355531 11 ((8295355531-1)/479) [false,true,true,false,true,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime7,h7,prime11,h11,prime17,h17,prime479,h479,True.intro⟩

theorem prime8295356767 : Nat.Prime 8295356767 := by
  apply prime_of_checked 8295356767 3 [2,3,30089,45949] (by decide +kernel)
  · exact @power_one 8295356767 3 (8295356767-1) [false,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8295356767)^((8295356767-1)/2) ≠ 1 :=
      @power_ne_one 8295356767 3 ((8295356767-1)/2) [true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8295356767)^((8295356767-1)/3) ≠ 1 :=
      @power_ne_one 8295356767 3 ((8295356767-1)/3) [false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h30089 : (3 : ZMod 8295356767)^((8295356767-1)/30089) ≠ 1 :=
      @power_ne_one 8295356767 3 ((8295356767-1)/30089) [false,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45949 : (3 : ZMod 8295356767)^((8295356767-1)/45949) ≠ 1 :=
      @power_ne_one 8295356767 3 ((8295356767-1)/45949) [false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime30089,h30089,prime45949,h45949,True.intro⟩

theorem prime8295359327 : Nat.Prime 8295359327 := by
  apply prime_of_checked 8295359327 5 [2,109,38052107] (by decide +kernel)
  · exact @power_one 8295359327 5 (8295359327-1) [false,true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8295359327)^((8295359327-1)/2) ≠ 1 :=
      @power_ne_one 8295359327 5 ((8295359327-1)/2) [true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 8295359327)^((8295359327-1)/109) ≠ 1 :=
      @power_ne_one 8295359327 5 ((8295359327-1)/109) [false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38052107 : (5 : ZMod 8295359327)^((8295359327-1)/38052107) ≠ 1 :=
      @power_ne_one 8295359327 5 ((8295359327-1)/38052107) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime109,h109,prime38052107,h38052107,True.intro⟩

theorem prime8295359351 : Nat.Prime 8295359351 := by
  apply prime_of_checked 8295359351 11 [2,5,5,1951,85037] (by decide +kernel)
  · exact @power_one 8295359351 11 (8295359351-1) [false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295359351)^((8295359351-1)/2) ≠ 1 :=
      @power_ne_one 8295359351 11 ((8295359351-1)/2) [true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295359351)^((8295359351-1)/5) ≠ 1 :=
      @power_ne_one 8295359351 11 ((8295359351-1)/5) [false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1951 : (11 : ZMod 8295359351)^((8295359351-1)/1951) ≠ 1 :=
      @power_ne_one 8295359351 11 ((8295359351-1)/1951) [false,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h85037 : (11 : ZMod 8295359351)^((8295359351-1)/85037) ≠ 1 :=
      @power_ne_one 8295359351 11 ((8295359351-1)/85037) [false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime1951,h1951,prime85037,h85037,True.intro⟩

theorem prime8295363443 : Nat.Prime 8295363443 := by
  apply prime_of_checked 8295363443 2 [2,4147681721] (by decide +kernel)
  · exact @power_one 8295363443 2 (8295363443-1) [false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295363443)^((8295363443-1)/2) ≠ 1 :=
      @power_ne_one 8295363443 2 ((8295363443-1)/2) [true,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4147681721 : (2 : ZMod 8295363443)^((8295363443-1)/4147681721) ≠ 1 :=
      @power_ne_one 8295363443 2 ((8295363443-1)/4147681721) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime4147681721,h4147681721,True.intro⟩

end A154258.ThreePrime91079
