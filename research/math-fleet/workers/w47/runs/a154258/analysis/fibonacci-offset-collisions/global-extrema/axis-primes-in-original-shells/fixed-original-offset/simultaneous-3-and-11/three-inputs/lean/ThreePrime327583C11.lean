import Mathlib
import ThreePrime327583C10
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime107247375881 : Nat.Prime 107247375881 := by
  apply prime_of_checked 107247375881 6 [2,2,2,5,79,4877,6959] (by decide +kernel)
  · exact @power_one 107247375881 6 (107247375881-1) [false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 107247375881)^((107247375881-1)/2) ≠ 1 :=
      @power_ne_one 107247375881 6 ((107247375881-1)/2) [false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 107247375881)^((107247375881-1)/5) ≠ 1 :=
      @power_ne_one 107247375881 6 ((107247375881-1)/5) [false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (6 : ZMod 107247375881)^((107247375881-1)/79) ≠ 1 :=
      @power_ne_one 107247375881 6 ((107247375881-1)/79) [false,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4877 : (6 : ZMod 107247375881)^((107247375881-1)/4877) ≠ 1 :=
      @power_ne_one 107247375881 6 ((107247375881-1)/4877) [false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6959 : (6 : ZMod 107247375881)^((107247375881-1)/6959) ≠ 1 :=
      @power_ne_one 107247375881 6 ((107247375881-1)/6959) [false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime79,h79,prime4877,h4877,prime6959,h6959,True.intro⟩

theorem prime107261332097 : Nat.Prime 107261332097 := by
  apply prime_of_checked 107261332097 3 [2,2,2,2,2,2,2,29,28895833] (by decide +kernel)
  · exact @power_one 107261332097 3 (107261332097-1) [false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107261332097)^((107261332097-1)/2) ≠ 1 :=
      @power_ne_one 107261332097 3 ((107261332097-1)/2) [false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 107261332097)^((107261332097-1)/29) ≠ 1 :=
      @power_ne_one 107261332097 3 ((107261332097-1)/29) [false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h28895833 : (3 : ZMod 107261332097)^((107261332097-1)/28895833) ≠ 1 :=
      @power_ne_one 107261332097 3 ((107261332097-1)/28895833) [false,false,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime28895833,h28895833,True.intro⟩

theorem prime107271161623 : Nat.Prime 107271161623 := by
  apply prime_of_checked 107271161623 6 [2,3,3,3,83,23933771] (by decide +kernel)
  · exact @power_one 107271161623 6 (107271161623-1) [false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 107271161623)^((107271161623-1)/2) ≠ 1 :=
      @power_ne_one 107271161623 6 ((107271161623-1)/2) [true,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 107271161623)^((107271161623-1)/3) ≠ 1 :=
      @power_ne_one 107271161623 6 ((107271161623-1)/3) [false,true,false,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (6 : ZMod 107271161623)^((107271161623-1)/83) ≠ 1 :=
      @power_ne_one 107271161623 6 ((107271161623-1)/83) [false,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23933771 : (6 : ZMod 107271161623)^((107271161623-1)/23933771) ≠ 1 :=
      @power_ne_one 107271161623 6 ((107271161623-1)/23933771) [false,true,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime83,h83,prime23933771,h23933771,True.intro⟩

theorem prime107286464011 : Nat.Prime 107286464011 := by
  apply prime_of_checked 107286464011 14 [2,3,5,11,23,14135239] (by decide +kernel)
  · exact @power_one 107286464011 14 (107286464011-1) [false,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 107286464011)^((107286464011-1)/2) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/2) [true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 107286464011)^((107286464011-1)/3) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/3) [false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 107286464011)^((107286464011-1)/5) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/5) [false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (14 : ZMod 107286464011)^((107286464011-1)/11) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/11) [false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (14 : ZMod 107286464011)^((107286464011-1)/23) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/23) [false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14135239 : (14 : ZMod 107286464011)^((107286464011-1)/14135239) ≠ 1 :=
      @power_ne_one 107286464011 14 ((107286464011-1)/14135239) [false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime23,h23,prime14135239,h14135239,True.intro⟩

theorem prime107298241957 : Nat.Prime 107298241957 := by
  apply prime_of_checked 107298241957 5 [2,2,3,3,107,107,260329] (by decide +kernel)
  · exact @power_one 107298241957 5 (107298241957-1) [false,false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107298241957)^((107298241957-1)/2) ≠ 1 :=
      @power_ne_one 107298241957 5 ((107298241957-1)/2) [false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 107298241957)^((107298241957-1)/3) ≠ 1 :=
      @power_ne_one 107298241957 5 ((107298241957-1)/3) [false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 107298241957)^((107298241957-1)/107) ≠ 1 :=
      @power_ne_one 107298241957 5 ((107298241957-1)/107) [false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h260329 : (5 : ZMod 107298241957)^((107298241957-1)/260329) ≠ 1 :=
      @power_ne_one 107298241957 5 ((107298241957-1)/260329) [false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime107,h107,prime107,h107,prime260329,h260329,True.intro⟩

theorem prime107301394423 : Nat.Prime 107301394423 := by
  apply prime_of_checked 107301394423 3 [2,3,3,739,8066561] (by decide +kernel)
  · exact @power_one 107301394423 3 (107301394423-1) [false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107301394423)^((107301394423-1)/2) ≠ 1 :=
      @power_ne_one 107301394423 3 ((107301394423-1)/2) [true,true,false,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107301394423)^((107301394423-1)/3) ≠ 1 :=
      @power_ne_one 107301394423 3 ((107301394423-1)/3) [false,true,false,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h739 : (3 : ZMod 107301394423)^((107301394423-1)/739) ≠ 1 :=
      @power_ne_one 107301394423 3 ((107301394423-1)/739) [false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8066561 : (3 : ZMod 107301394423)^((107301394423-1)/8066561) ≠ 1 :=
      @power_ne_one 107301394423 3 ((107301394423-1)/8066561) [false,true,true,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime739,h739,prime8066561,h8066561,True.intro⟩

theorem prime107303944603 : Nat.Prime 107303944603 := by
  apply prime_of_checked 107303944603 2 [2,3,45833,390199] (by decide +kernel)
  · exact @power_one 107303944603 2 (107303944603-1) [false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107303944603)^((107303944603-1)/2) ≠ 1 :=
      @power_ne_one 107303944603 2 ((107303944603-1)/2) [true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107303944603)^((107303944603-1)/3) ≠ 1 :=
      @power_ne_one 107303944603 2 ((107303944603-1)/3) [false,true,true,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45833 : (2 : ZMod 107303944603)^((107303944603-1)/45833) ≠ 1 :=
      @power_ne_one 107303944603 2 ((107303944603-1)/45833) [false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h390199 : (2 : ZMod 107303944603)^((107303944603-1)/390199) ≠ 1 :=
      @power_ne_one 107303944603 2 ((107303944603-1)/390199) [false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime45833,h45833,prime390199,h390199,True.intro⟩

theorem prime107304898277 : Nat.Prime 107304898277 := by
  apply prime_of_checked 107304898277 2 [2,2,26826224569] (by decide +kernel)
  · exact @power_one 107304898277 2 (107304898277-1) [false,false,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107304898277)^((107304898277-1)/2) ≠ 1 :=
      @power_ne_one 107304898277 2 ((107304898277-1)/2) [false,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26826224569 : (2 : ZMod 107304898277)^((107304898277-1)/26826224569) ≠ 1 :=
      @power_ne_one 107304898277 2 ((107304898277-1)/26826224569) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime26826224569,h26826224569,True.intro⟩

theorem prime107304918949 : Nat.Prime 107304918949 := by
  apply prime_of_checked 107304918949 6 [2,2,3,3,193,15444001] (by decide +kernel)
  · exact @power_one 107304918949 6 (107304918949-1) [false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 107304918949)^((107304918949-1)/2) ≠ 1 :=
      @power_ne_one 107304918949 6 ((107304918949-1)/2) [false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 107304918949)^((107304918949-1)/3) ≠ 1 :=
      @power_ne_one 107304918949 6 ((107304918949-1)/3) [false,false,true,true,false,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h193 : (6 : ZMod 107304918949)^((107304918949-1)/193) ≠ 1 :=
      @power_ne_one 107304918949 6 ((107304918949-1)/193) [false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15444001 : (6 : ZMod 107304918949)^((107304918949-1)/15444001) ≠ 1 :=
      @power_ne_one 107304918949 6 ((107304918949-1)/15444001) [false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime193,h193,prime15444001,h15444001,True.intro⟩

theorem prime107307096881 : Nat.Prime 107307096881 := by
  apply prime_of_checked 107307096881 7 [2,2,2,2,5,29,46253059] (by decide +kernel)
  · exact @power_one 107307096881 7 (107307096881-1) [false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107307096881)^((107307096881-1)/2) ≠ 1 :=
      @power_ne_one 107307096881 7 ((107307096881-1)/2) [false,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 107307096881)^((107307096881-1)/5) ≠ 1 :=
      @power_ne_one 107307096881 7 ((107307096881-1)/5) [false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 107307096881)^((107307096881-1)/29) ≠ 1 :=
      @power_ne_one 107307096881 7 ((107307096881-1)/29) [false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h46253059 : (7 : ZMod 107307096881)^((107307096881-1)/46253059) ≠ 1 :=
      @power_ne_one 107307096881 7 ((107307096881-1)/46253059) [false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime29,h29,prime46253059,h46253059,True.intro⟩

theorem prime107308443527 : Nat.Prime 107308443527 := by
  apply prime_of_checked 107308443527 5 [2,2027,4373,6053] (by decide +kernel)
  · exact @power_one 107308443527 5 (107308443527-1) [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107308443527)^((107308443527-1)/2) ≠ 1 :=
      @power_ne_one 107308443527 5 ((107308443527-1)/2) [true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2027 : (5 : ZMod 107308443527)^((107308443527-1)/2027) ≠ 1 :=
      @power_ne_one 107308443527 5 ((107308443527-1)/2027) [false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4373 : (5 : ZMod 107308443527)^((107308443527-1)/4373) ≠ 1 :=
      @power_ne_one 107308443527 5 ((107308443527-1)/4373) [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6053 : (5 : ZMod 107308443527)^((107308443527-1)/6053) ≠ 1 :=
      @power_ne_one 107308443527 5 ((107308443527-1)/6053) [false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2027,h2027,prime4373,h4373,prime6053,h6053,True.intro⟩

theorem prime107308815683 : Nat.Prime 107308815683 := by
  apply prime_of_checked 107308815683 2 [2,389,137929069] (by decide +kernel)
  · exact @power_one 107308815683 2 (107308815683-1) [false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107308815683)^((107308815683-1)/2) ≠ 1 :=
      @power_ne_one 107308815683 2 ((107308815683-1)/2) [true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h389 : (2 : ZMod 107308815683)^((107308815683-1)/389) ≠ 1 :=
      @power_ne_one 107308815683 2 ((107308815683-1)/389) [false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137929069 : (2 : ZMod 107308815683)^((107308815683-1)/137929069) ≠ 1 :=
      @power_ne_one 107308815683 2 ((107308815683-1)/137929069) [false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime389,h389,prime137929069,h137929069,True.intro⟩

theorem prime107308815707 : Nat.Prime 107308815707 := by
  apply prime_of_checked 107308815707 2 [2,149,991,363367] (by decide +kernel)
  · exact @power_one 107308815707 2 (107308815707-1) [false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107308815707)^((107308815707-1)/2) ≠ 1 :=
      @power_ne_one 107308815707 2 ((107308815707-1)/2) [true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 107308815707)^((107308815707-1)/149) ≠ 1 :=
      @power_ne_one 107308815707 2 ((107308815707-1)/149) [false,true,false,false,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h991 : (2 : ZMod 107308815707)^((107308815707-1)/991) ≠ 1 :=
      @power_ne_one 107308815707 2 ((107308815707-1)/991) [false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h363367 : (2 : ZMod 107308815707)^((107308815707-1)/363367) ≠ 1 :=
      @power_ne_one 107308815707 2 ((107308815707-1)/363367) [false,true,true,false,true,false,false,true,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime149,h149,prime991,h991,prime363367,h363367,True.intro⟩

theorem prime107308903547 : Nat.Prime 107308903547 := by
  apply prime_of_checked 107308903547 2 [2,13,23,179446327] (by decide +kernel)
  · exact @power_one 107308903547 2 (107308903547-1) [false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107308903547)^((107308903547-1)/2) ≠ 1 :=
      @power_ne_one 107308903547 2 ((107308903547-1)/2) [true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 107308903547)^((107308903547-1)/13) ≠ 1 :=
      @power_ne_one 107308903547 2 ((107308903547-1)/13) [false,true,false,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 107308903547)^((107308903547-1)/23) ≠ 1 :=
      @power_ne_one 107308903547 2 ((107308903547-1)/23) [false,true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179446327 : (2 : ZMod 107308903547)^((107308903547-1)/179446327) ≠ 1 :=
      @power_ne_one 107308903547 2 ((107308903547-1)/179446327) [false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime23,h23,prime179446327,h179446327,True.intro⟩

theorem prime107309451329 : Nat.Prime 107309451329 := by
  apply prime_of_checked 107309451329 3 [2,2,2,2,2,2,971,1726787] (by decide +kernel)
  · exact @power_one 107309451329 3 (107309451329-1) [false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107309451329)^((107309451329-1)/2) ≠ 1 :=
      @power_ne_one 107309451329 3 ((107309451329-1)/2) [false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h971 : (3 : ZMod 107309451329)^((107309451329-1)/971) ≠ 1 :=
      @power_ne_one 107309451329 3 ((107309451329-1)/971) [false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1726787 : (3 : ZMod 107309451329)^((107309451329-1)/1726787) ≠ 1 :=
      @power_ne_one 107309451329 3 ((107309451329-1)/1726787) [false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime971,h971,prime1726787,h1726787,True.intro⟩

theorem prime107309647579 : Nat.Prime 107309647579 := by
  apply prime_of_checked 107309647579 2 [2,3,7,13877,184117] (by decide +kernel)
  · exact @power_one 107309647579 2 (107309647579-1) [false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107309647579)^((107309647579-1)/2) ≠ 1 :=
      @power_ne_one 107309647579 2 ((107309647579-1)/2) [true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107309647579)^((107309647579-1)/3) ≠ 1 :=
      @power_ne_one 107309647579 2 ((107309647579-1)/3) [false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 107309647579)^((107309647579-1)/7) ≠ 1 :=
      @power_ne_one 107309647579 2 ((107309647579-1)/7) [false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13877 : (2 : ZMod 107309647579)^((107309647579-1)/13877) ≠ 1 :=
      @power_ne_one 107309647579 2 ((107309647579-1)/13877) [false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h184117 : (2 : ZMod 107309647579)^((107309647579-1)/184117) ≠ 1 :=
      @power_ne_one 107309647579 2 ((107309647579-1)/184117) [false,true,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime13877,h13877,prime184117,h184117,True.intro⟩

theorem prime107310128399 : Nat.Prime 107310128399 := by
  apply prime_of_checked 107310128399 11 [2,11,17,163,1760279] (by decide +kernel)
  · exact @power_one 107310128399 11 (107310128399-1) [false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 107310128399)^((107310128399-1)/2) ≠ 1 :=
      @power_ne_one 107310128399 11 ((107310128399-1)/2) [true,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 107310128399)^((107310128399-1)/11) ≠ 1 :=
      @power_ne_one 107310128399 11 ((107310128399-1)/11) [false,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 107310128399)^((107310128399-1)/17) ≠ 1 :=
      @power_ne_one 107310128399 11 ((107310128399-1)/17) [false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (11 : ZMod 107310128399)^((107310128399-1)/163) ≠ 1 :=
      @power_ne_one 107310128399 11 ((107310128399-1)/163) [false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1760279 : (11 : ZMod 107310128399)^((107310128399-1)/1760279) ≠ 1 :=
      @power_ne_one 107310128399 11 ((107310128399-1)/1760279) [false,true,false,false,false,true,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime17,h17,prime163,h163,prime1760279,h1760279,True.intro⟩

theorem prime107310128423 : Nat.Prime 107310128423 := by
  apply prime_of_checked 107310128423 5 [2,7,349,1877,11701] (by decide +kernel)
  · exact @power_one 107310128423 5 (107310128423-1) [false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107310128423)^((107310128423-1)/2) ≠ 1 :=
      @power_ne_one 107310128423 5 ((107310128423-1)/2) [true,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 107310128423)^((107310128423-1)/7) ≠ 1 :=
      @power_ne_one 107310128423 5 ((107310128423-1)/7) [false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h349 : (5 : ZMod 107310128423)^((107310128423-1)/349) ≠ 1 :=
      @power_ne_one 107310128423 5 ((107310128423-1)/349) [false,true,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1877 : (5 : ZMod 107310128423)^((107310128423-1)/1877) ≠ 1 :=
      @power_ne_one 107310128423 5 ((107310128423-1)/1877) [false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11701 : (5 : ZMod 107310128423)^((107310128423-1)/11701) ≠ 1 :=
      @power_ne_one 107310128423 5 ((107310128423-1)/11701) [false,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime349,h349,prime1877,h1877,prime11701,h11701,True.intro⟩

theorem prime107310174767 : Nat.Prime 107310174767 := by
  apply prime_of_checked 107310174767 5 [2,29,1321,1400587] (by decide +kernel)
  · exact @power_one 107310174767 5 (107310174767-1) [false,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107310174767)^((107310174767-1)/2) ≠ 1 :=
      @power_ne_one 107310174767 5 ((107310174767-1)/2) [true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 107310174767)^((107310174767-1)/29) ≠ 1 :=
      @power_ne_one 107310174767 5 ((107310174767-1)/29) [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1321 : (5 : ZMod 107310174767)^((107310174767-1)/1321) ≠ 1 :=
      @power_ne_one 107310174767 5 ((107310174767-1)/1321) [false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1400587 : (5 : ZMod 107310174767)^((107310174767-1)/1400587) ≠ 1 :=
      @power_ne_one 107310174767 5 ((107310174767-1)/1400587) [false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime1321,h1321,prime1400587,h1400587,True.intro⟩

theorem prime107310221159 : Nat.Prime 107310221159 := by
  apply prime_of_checked 107310221159 11 [2,7,89,86123773] (by decide +kernel)
  · exact @power_one 107310221159 11 (107310221159-1) [false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 107310221159)^((107310221159-1)/2) ≠ 1 :=
      @power_ne_one 107310221159 11 ((107310221159-1)/2) [true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 107310221159)^((107310221159-1)/7) ≠ 1 :=
      @power_ne_one 107310221159 11 ((107310221159-1)/7) [false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (11 : ZMod 107310221159)^((107310221159-1)/89) ≠ 1 :=
      @power_ne_one 107310221159 11 ((107310221159-1)/89) [false,true,true,false,true,false,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h86123773 : (11 : ZMod 107310221159)^((107310221159-1)/86123773) ≠ 1 :=
      @power_ne_one 107310221159 11 ((107310221159-1)/86123773) [false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime89,h89,prime86123773,h86123773,True.intro⟩

theorem prime107310249737 : Nat.Prime 107310249737 := by
  apply prime_of_checked 107310249737 3 [2,2,2,23,109,5350531] (by decide +kernel)
  · exact @power_one 107310249737 3 (107310249737-1) [false,false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310249737)^((107310249737-1)/2) ≠ 1 :=
      @power_ne_one 107310249737 3 ((107310249737-1)/2) [false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 107310249737)^((107310249737-1)/23) ≠ 1 :=
      @power_ne_one 107310249737 3 ((107310249737-1)/23) [false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 107310249737)^((107310249737-1)/109) ≠ 1 :=
      @power_ne_one 107310249737 3 ((107310249737-1)/109) [false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5350531 : (3 : ZMod 107310249737)^((107310249737-1)/5350531) ≠ 1 :=
      @power_ne_one 107310249737 3 ((107310249737-1)/5350531) [false,false,false,true,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime23,h23,prime109,h109,prime5350531,h5350531,True.intro⟩

theorem prime107310249797 : Nat.Prime 107310249797 := by
  apply prime_of_checked 107310249797 2 [2,2,19,233,1697,3571] (by decide +kernel)
  · exact @power_one 107310249797 2 (107310249797-1) [false,false,true,false,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310249797)^((107310249797-1)/2) ≠ 1 :=
      @power_ne_one 107310249797 2 ((107310249797-1)/2) [false,true,false,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 107310249797)^((107310249797-1)/19) ≠ 1 :=
      @power_ne_one 107310249797 2 ((107310249797-1)/19) [false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 107310249797)^((107310249797-1)/233) ≠ 1 :=
      @power_ne_one 107310249797 2 ((107310249797-1)/233) [false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1697 : (2 : ZMod 107310249797)^((107310249797-1)/1697) ≠ 1 :=
      @power_ne_one 107310249797 2 ((107310249797-1)/1697) [false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3571 : (2 : ZMod 107310249797)^((107310249797-1)/3571) ≠ 1 :=
      @power_ne_one 107310249797 2 ((107310249797-1)/3571) [false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime233,h233,prime1697,h1697,prime3571,h3571,True.intro⟩

theorem prime107310249811 : Nat.Prime 107310249811 := by
  apply prime_of_checked 107310249811 2 [2,3,3,5,281,4243189] (by decide +kernel)
  · exact @power_one 107310249811 2 (107310249811-1) [false,true,false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310249811)^((107310249811-1)/2) ≠ 1 :=
      @power_ne_one 107310249811 2 ((107310249811-1)/2) [true,false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107310249811)^((107310249811-1)/3) ≠ 1 :=
      @power_ne_one 107310249811 2 ((107310249811-1)/3) [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 107310249811)^((107310249811-1)/5) ≠ 1 :=
      @power_ne_one 107310249811 2 ((107310249811-1)/5) [false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 107310249811)^((107310249811-1)/281) ≠ 1 :=
      @power_ne_one 107310249811 2 ((107310249811-1)/281) [false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4243189 : (2 : ZMod 107310249811)^((107310249811-1)/4243189) ≠ 1 :=
      @power_ne_one 107310249811 2 ((107310249811-1)/4243189) [false,true,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime281,h281,prime4243189,h4243189,True.intro⟩

theorem prime107310425329 : Nat.Prime 107310425329 := by
  apply prime_of_checked 107310425329 11 [2,2,2,2,3,3,745211287] (by decide +kernel)
  · exact @power_one 107310425329 11 (107310425329-1) [false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 107310425329)^((107310425329-1)/2) ≠ 1 :=
      @power_ne_one 107310425329 11 ((107310425329-1)/2) [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 107310425329)^((107310425329-1)/3) ≠ 1 :=
      @power_ne_one 107310425329 11 ((107310425329-1)/3) [false,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h745211287 : (11 : ZMod 107310425329)^((107310425329-1)/745211287) ≠ 1 :=
      @power_ne_one 107310425329 11 ((107310425329-1)/745211287) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime745211287,h745211287,True.intro⟩

theorem prime107310433403 : Nat.Prime 107310433403 := by
  apply prime_of_checked 107310433403 2 [2,53655216701] (by decide +kernel)
  · exact @power_one 107310433403 2 (107310433403-1) [false,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310433403)^((107310433403-1)/2) ≠ 1 :=
      @power_ne_one 107310433403 2 ((107310433403-1)/2) [true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53655216701 : (2 : ZMod 107310433403)^((107310433403-1)/53655216701) ≠ 1 :=
      @power_ne_one 107310433403 2 ((107310433403-1)/53655216701) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime53655216701,h53655216701,True.intro⟩

theorem prime107310468841 : Nat.Prime 107310468841 := by
  apply prime_of_checked 107310468841 37 [2,2,2,3,5,17,52603171] (by decide +kernel)
  · exact @power_one 107310468841 37 (107310468841-1) [false,false,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (37 : ZMod 107310468841)^((107310468841-1)/2) ≠ 1 :=
      @power_ne_one 107310468841 37 ((107310468841-1)/2) [false,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (37 : ZMod 107310468841)^((107310468841-1)/3) ≠ 1 :=
      @power_ne_one 107310468841 37 ((107310468841-1)/3) [false,false,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (37 : ZMod 107310468841)^((107310468841-1)/5) ≠ 1 :=
      @power_ne_one 107310468841 37 ((107310468841-1)/5) [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (37 : ZMod 107310468841)^((107310468841-1)/17) ≠ 1 :=
      @power_ne_one 107310468841 37 ((107310468841-1)/17) [false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h52603171 : (37 : ZMod 107310468841)^((107310468841-1)/52603171) ≠ 1 :=
      @power_ne_one 107310468841 37 ((107310468841-1)/52603171) [false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime17,h17,prime52603171,h52603171,True.intro⟩

theorem prime107310526139 : Nat.Prime 107310526139 := by
  apply prime_of_checked 107310526139 2 [2,53655263069] (by decide +kernel)
  · exact @power_one 107310526139 2 (107310526139-1) [false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310526139)^((107310526139-1)/2) ≠ 1 :=
      @power_ne_one 107310526139 2 ((107310526139-1)/2) [true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53655263069 : (2 : ZMod 107310526139)^((107310526139-1)/53655263069) ≠ 1 :=
      @power_ne_one 107310526139 2 ((107310526139-1)/53655263069) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime53655263069,h53655263069,True.intro⟩

theorem prime107310556681 : Nat.Prime 107310556681 := by
  apply prime_of_checked 107310556681 14 [2,2,2,3,5,109,8204171] (by decide +kernel)
  · exact @power_one 107310556681 14 (107310556681-1) [false,false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 107310556681)^((107310556681-1)/2) ≠ 1 :=
      @power_ne_one 107310556681 14 ((107310556681-1)/2) [false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 107310556681)^((107310556681-1)/3) ≠ 1 :=
      @power_ne_one 107310556681 14 ((107310556681-1)/3) [false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 107310556681)^((107310556681-1)/5) ≠ 1 :=
      @power_ne_one 107310556681 14 ((107310556681-1)/5) [false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (14 : ZMod 107310556681)^((107310556681-1)/109) ≠ 1 :=
      @power_ne_one 107310556681 14 ((107310556681-1)/109) [false,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8204171 : (14 : ZMod 107310556681)^((107310556681-1)/8204171) ≠ 1 :=
      @power_ne_one 107310556681 14 ((107310556681-1)/8204171) [false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime109,h109,prime8204171,h8204171,True.intro⟩

theorem prime107310567467 : Nat.Prime 107310567467 := by
  apply prime_of_checked 107310567467 2 [2,101,6733,78901] (by decide +kernel)
  · exact @power_one 107310567467 2 (107310567467-1) [false,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310567467)^((107310567467-1)/2) ≠ 1 :=
      @power_ne_one 107310567467 2 ((107310567467-1)/2) [true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 107310567467)^((107310567467-1)/101) ≠ 1 :=
      @power_ne_one 107310567467 2 ((107310567467-1)/101) [false,true,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6733 : (2 : ZMod 107310567467)^((107310567467-1)/6733) ≠ 1 :=
      @power_ne_one 107310567467 2 ((107310567467-1)/6733) [false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h78901 : (2 : ZMod 107310567467)^((107310567467-1)/78901) ≠ 1 :=
      @power_ne_one 107310567467 2 ((107310567467-1)/78901) [false,true,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime101,h101,prime6733,h6733,prime78901,h78901,True.intro⟩

theorem prime107310572507 : Nat.Prime 107310572507 := by
  apply prime_of_checked 107310572507 2 [2,17,3156193309] (by decide +kernel)
  · exact @power_one 107310572507 2 (107310572507-1) [false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310572507)^((107310572507-1)/2) ≠ 1 :=
      @power_ne_one 107310572507 2 ((107310572507-1)/2) [true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 107310572507)^((107310572507-1)/17) ≠ 1 :=
      @power_ne_one 107310572507 2 ((107310572507-1)/17) [false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3156193309 : (2 : ZMod 107310572507)^((107310572507-1)/3156193309) ≠ 1 :=
      @power_ne_one 107310572507 2 ((107310572507-1)/3156193309) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime3156193309,h3156193309,True.intro⟩

theorem prime107310583469 : Nat.Prime 107310583469 := by
  apply prime_of_checked 107310583469 2 [2,2,11,83,29384059] (by decide +kernel)
  · exact @power_one 107310583469 2 (107310583469-1) [false,false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310583469)^((107310583469-1)/2) ≠ 1 :=
      @power_ne_one 107310583469 2 ((107310583469-1)/2) [false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 107310583469)^((107310583469-1)/11) ≠ 1 :=
      @power_ne_one 107310583469 2 ((107310583469-1)/11) [false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 107310583469)^((107310583469-1)/83) ≠ 1 :=
      @power_ne_one 107310583469 2 ((107310583469-1)/83) [false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29384059 : (2 : ZMod 107310583469)^((107310583469-1)/29384059) ≠ 1 :=
      @power_ne_one 107310583469 2 ((107310583469-1)/29384059) [false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime83,h83,prime29384059,h29384059,True.intro⟩

theorem prime107310592079 : Nat.Prime 107310592079 := by
  apply prime_of_checked 107310592079 11 [2,421,127447259] (by decide +kernel)
  · exact @power_one 107310592079 11 (107310592079-1) [false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 107310592079)^((107310592079-1)/2) ≠ 1 :=
      @power_ne_one 107310592079 11 ((107310592079-1)/2) [true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h421 : (11 : ZMod 107310592079)^((107310592079-1)/421) ≠ 1 :=
      @power_ne_one 107310592079 11 ((107310592079-1)/421) [false,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127447259 : (11 : ZMod 107310592079)^((107310592079-1)/127447259) ≠ 1 :=
      @power_ne_one 107310592079 11 ((107310592079-1)/127447259) [false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime421,h421,prime127447259,h127447259,True.intro⟩

theorem prime107310592087 : Nat.Prime 107310592087 := by
  apply prime_of_checked 107310592087 3 [2,3,6899,2592419] (by decide +kernel)
  · exact @power_one 107310592087 3 (107310592087-1) [false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310592087)^((107310592087-1)/2) ≠ 1 :=
      @power_ne_one 107310592087 3 ((107310592087-1)/2) [true,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107310592087)^((107310592087-1)/3) ≠ 1 :=
      @power_ne_one 107310592087 3 ((107310592087-1)/3) [false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6899 : (3 : ZMod 107310592087)^((107310592087-1)/6899) ≠ 1 :=
      @power_ne_one 107310592087 3 ((107310592087-1)/6899) [false,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2592419 : (3 : ZMod 107310592087)^((107310592087-1)/2592419) ≠ 1 :=
      @power_ne_one 107310592087 3 ((107310592087-1)/2592419) [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime6899,h6899,prime2592419,h2592419,True.intro⟩

theorem prime107310596999 : Nat.Prime 107310596999 := by
  apply prime_of_checked 107310596999 7 [2,11,11,443432219] (by decide +kernel)
  · exact @power_one 107310596999 7 (107310596999-1) [false,true,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107310596999)^((107310596999-1)/2) ≠ 1 :=
      @power_ne_one 107310596999 7 ((107310596999-1)/2) [true,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 107310596999)^((107310596999-1)/11) ≠ 1 :=
      @power_ne_one 107310596999 7 ((107310596999-1)/11) [false,true,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h443432219 : (7 : ZMod 107310596999)^((107310596999-1)/443432219) ≠ 1 :=
      @power_ne_one 107310596999 7 ((107310596999-1)/443432219) [false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime11,h11,prime443432219,h443432219,True.intro⟩

theorem prime107310600193 : Nat.Prime 107310600193 := by
  apply prime_of_checked 107310600193 5 [2,2,2,2,2,2,2,2,2,2,2,2,3,41,212999] (by decide +kernel)
  · exact @power_one 107310600193 5 (107310600193-1) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107310600193)^((107310600193-1)/2) ≠ 1 :=
      @power_ne_one 107310600193 5 ((107310600193-1)/2) [false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 107310600193)^((107310600193-1)/3) ≠ 1 :=
      @power_ne_one 107310600193 5 ((107310600193-1)/3) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 107310600193)^((107310600193-1)/41) ≠ 1 :=
      @power_ne_one 107310600193 5 ((107310600193-1)/41) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h212999 : (5 : ZMod 107310600193)^((107310600193-1)/212999) ≠ 1 :=
      @power_ne_one 107310600193 5 ((107310600193-1)/212999) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime41,h41,prime212999,h212999,True.intro⟩

theorem prime107310601091 : Nat.Prime 107310601091 := by
  apply prime_of_checked 107310601091 2 [2,5,7,11,139364417] (by decide +kernel)
  · exact @power_one 107310601091 2 (107310601091-1) [false,true,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310601091)^((107310601091-1)/2) ≠ 1 :=
      @power_ne_one 107310601091 2 ((107310601091-1)/2) [true,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 107310601091)^((107310601091-1)/5) ≠ 1 :=
      @power_ne_one 107310601091 2 ((107310601091-1)/5) [false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 107310601091)^((107310601091-1)/7) ≠ 1 :=
      @power_ne_one 107310601091 2 ((107310601091-1)/7) [false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 107310601091)^((107310601091-1)/11) ≠ 1 :=
      @power_ne_one 107310601091 2 ((107310601091-1)/11) [false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139364417 : (2 : ZMod 107310601091)^((107310601091-1)/139364417) ≠ 1 :=
      @power_ne_one 107310601091 2 ((107310601091-1)/139364417) [false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime11,h11,prime139364417,h139364417,True.intro⟩

theorem prime107310610921 : Nat.Prime 107310610921 := by
  apply prime_of_checked 107310610921 7 [2,2,2,3,5,571,1566121] (by decide +kernel)
  · exact @power_one 107310610921 7 (107310610921-1) [false,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107310610921)^((107310610921-1)/2) ≠ 1 :=
      @power_ne_one 107310610921 7 ((107310610921-1)/2) [false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 107310610921)^((107310610921-1)/3) ≠ 1 :=
      @power_ne_one 107310610921 7 ((107310610921-1)/3) [false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 107310610921)^((107310610921-1)/5) ≠ 1 :=
      @power_ne_one 107310610921 7 ((107310610921-1)/5) [false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (7 : ZMod 107310610921)^((107310610921-1)/571) ≠ 1 :=
      @power_ne_one 107310610921 7 ((107310610921-1)/571) [false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1566121 : (7 : ZMod 107310610921)^((107310610921-1)/1566121) ≠ 1 :=
      @power_ne_one 107310610921 7 ((107310610921-1)/1566121) [false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime571,h571,prime1566121,h1566121,True.intro⟩

theorem prime107310610961 : Nat.Prime 107310610961 := by
  apply prime_of_checked 107310610961 3 [2,2,2,2,5,7,17,11272123] (by decide +kernel)
  · exact @power_one 107310610961 3 (107310610961-1) [false,false,false,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310610961)^((107310610961-1)/2) ≠ 1 :=
      @power_ne_one 107310610961 3 ((107310610961-1)/2) [false,false,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107310610961)^((107310610961-1)/5) ≠ 1 :=
      @power_ne_one 107310610961 3 ((107310610961-1)/5) [false,false,false,false,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 107310610961)^((107310610961-1)/7) ≠ 1 :=
      @power_ne_one 107310610961 3 ((107310610961-1)/7) [false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 107310610961)^((107310610961-1)/17) ≠ 1 :=
      @power_ne_one 107310610961 3 ((107310610961-1)/17) [false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11272123 : (3 : ZMod 107310610961)^((107310610961-1)/11272123) ≠ 1 :=
      @power_ne_one 107310610961 3 ((107310610961-1)/11272123) [false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime17,h17,prime11272123,h11272123,True.intro⟩

theorem prime107310610969 : Nat.Prime 107310610969 := by
  apply prime_of_checked 107310610969 19 [2,2,2,3,11,5927,68581] (by decide +kernel)
  · exact @power_one 107310610969 19 (107310610969-1) [false,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 107310610969)^((107310610969-1)/2) ≠ 1 :=
      @power_ne_one 107310610969 19 ((107310610969-1)/2) [false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 107310610969)^((107310610969-1)/3) ≠ 1 :=
      @power_ne_one 107310610969 19 ((107310610969-1)/3) [false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (19 : ZMod 107310610969)^((107310610969-1)/11) ≠ 1 :=
      @power_ne_one 107310610969 19 ((107310610969-1)/11) [false,false,false,true,false,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5927 : (19 : ZMod 107310610969)^((107310610969-1)/5927) ≠ 1 :=
      @power_ne_one 107310610969 19 ((107310610969-1)/5927) [false,false,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h68581 : (19 : ZMod 107310610969)^((107310610969-1)/68581) ≠ 1 :=
      @power_ne_one 107310610969 19 ((107310610969-1)/68581) [false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime5927,h5927,prime68581,h68581,True.intro⟩

theorem prime107310617647 : Nat.Prime 107310617647 := by
  apply prime_of_checked 107310617647 5 [2,3,17885102941] (by decide +kernel)
  · exact @power_one 107310617647 5 (107310617647-1) [false,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107310617647)^((107310617647-1)/2) ≠ 1 :=
      @power_ne_one 107310617647 5 ((107310617647-1)/2) [true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 107310617647)^((107310617647-1)/3) ≠ 1 :=
      @power_ne_one 107310617647 5 ((107310617647-1)/3) [false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17885102941 : (5 : ZMod 107310617647)^((107310617647-1)/17885102941) ≠ 1 :=
      @power_ne_one 107310617647 5 ((107310617647-1)/17885102941) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17885102941,h17885102941,True.intro⟩

end A154258.ThreePrime327583
