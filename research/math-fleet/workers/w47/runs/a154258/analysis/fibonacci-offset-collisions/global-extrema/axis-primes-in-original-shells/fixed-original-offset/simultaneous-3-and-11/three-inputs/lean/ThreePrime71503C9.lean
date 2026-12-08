import Mathlib
import ThreePrime71503C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime4992864103 : Nat.Prime 4992864103 := by
  apply prime_of_checked 4992864103 3 [2,3,3,13033,21283] (by decide +kernel)
  · exact @power_one 4992864103 3 (4992864103-1) [false,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4992864103)^((4992864103-1)/2) ≠ 1 :=
      @power_ne_one 4992864103 3 ((4992864103-1)/2) [true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4992864103)^((4992864103-1)/3) ≠ 1 :=
      @power_ne_one 4992864103 3 ((4992864103-1)/3) [false,true,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13033 : (3 : ZMod 4992864103)^((4992864103-1)/13033) ≠ 1 :=
      @power_ne_one 4992864103 3 ((4992864103-1)/13033) [false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21283 : (3 : ZMod 4992864103)^((4992864103-1)/21283) ≠ 1 :=
      @power_ne_one 4992864103 3 ((4992864103-1)/21283) [false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13033,h13033,prime21283,h21283,True.intro⟩

theorem prime4992864119 : Nat.Prime 4992864119 := by
  apply prime_of_checked 4992864119 17 [2,11,19,1229,9719] (by decide +kernel)
  · exact @power_one 4992864119 17 (4992864119-1) [false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 4992864119)^((4992864119-1)/2) ≠ 1 :=
      @power_ne_one 4992864119 17 ((4992864119-1)/2) [true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 4992864119)^((4992864119-1)/11) ≠ 1 :=
      @power_ne_one 4992864119 17 ((4992864119-1)/11) [false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 4992864119)^((4992864119-1)/19) ≠ 1 :=
      @power_ne_one 4992864119 17 ((4992864119-1)/19) [false,true,false,false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1229 : (17 : ZMod 4992864119)^((4992864119-1)/1229) ≠ 1 :=
      @power_ne_one 4992864119 17 ((4992864119-1)/1229) [false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9719 : (17 : ZMod 4992864119)^((4992864119-1)/9719) ≠ 1 :=
      @power_ne_one 4992864119 17 ((4992864119-1)/9719) [false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime19,h19,prime1229,h1229,prime9719,h9719,True.intro⟩

theorem prime5049432593 : Nat.Prime 5049432593 := by
  apply prime_of_checked 5049432593 3 [2,2,2,2,47,6714671] (by decide +kernel)
  · exact @power_one 5049432593 3 (5049432593-1) [false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5049432593)^((5049432593-1)/2) ≠ 1 :=
      @power_ne_one 5049432593 3 ((5049432593-1)/2) [false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 5049432593)^((5049432593-1)/47) ≠ 1 :=
      @power_ne_one 5049432593 3 ((5049432593-1)/47) [false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6714671 : (3 : ZMod 5049432593)^((5049432593-1)/6714671) ≠ 1 :=
      @power_ne_one 5049432593 3 ((5049432593-1)/6714671) [false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime47,h47,prime6714671,h6714671,True.intro⟩

theorem prime5051983459 : Nat.Prime 5051983459 := by
  apply prime_of_checked 5051983459 10 [2,3,841997243] (by decide +kernel)
  · exact @power_one 5051983459 10 (5051983459-1) [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5051983459)^((5051983459-1)/2) ≠ 1 :=
      @power_ne_one 5051983459 10 ((5051983459-1)/2) [true,false,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5051983459)^((5051983459-1)/3) ≠ 1 :=
      @power_ne_one 5051983459 10 ((5051983459-1)/3) [false,true,true,false,true,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h841997243 : (10 : ZMod 5051983459)^((5051983459-1)/841997243) ≠ 1 :=
      @power_ne_one 5051983459 10 ((5051983459-1)/841997243) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime841997243,h841997243,True.intro⟩

theorem prime5066081771 : Nat.Prime 5066081771 := by
  apply prime_of_checked 5066081771 6 [2,5,17,41,726841] (by decide +kernel)
  · exact @power_one 5066081771 6 (5066081771-1) [false,true,false,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5066081771)^((5066081771-1)/2) ≠ 1 :=
      @power_ne_one 5066081771 6 ((5066081771-1)/2) [true,false,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 5066081771)^((5066081771-1)/5) ≠ 1 :=
      @power_ne_one 5066081771 6 ((5066081771-1)/5) [false,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 5066081771)^((5066081771-1)/17) ≠ 1 :=
      @power_ne_one 5066081771 6 ((5066081771-1)/17) [false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (6 : ZMod 5066081771)^((5066081771-1)/41) ≠ 1 :=
      @power_ne_one 5066081771 6 ((5066081771-1)/41) [false,true,false,true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h726841 : (6 : ZMod 5066081771)^((5066081771-1)/726841) ≠ 1 :=
      @power_ne_one 5066081771 6 ((5066081771-1)/726841) [false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime17,h17,prime41,h41,prime726841,h726841,True.intro⟩

theorem prime5066867419 : Nat.Prime 5066867419 := by
  apply prime_of_checked 5066867419 2 [2,3,43,2267,8663] (by decide +kernel)
  · exact @power_one 5066867419 2 (5066867419-1) [false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5066867419)^((5066867419-1)/2) ≠ 1 :=
      @power_ne_one 5066867419 2 ((5066867419-1)/2) [true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5066867419)^((5066867419-1)/3) ≠ 1 :=
      @power_ne_one 5066867419 2 ((5066867419-1)/3) [false,true,true,true,true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 5066867419)^((5066867419-1)/43) ≠ 1 :=
      @power_ne_one 5066867419 2 ((5066867419-1)/43) [false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2267 : (2 : ZMod 5066867419)^((5066867419-1)/2267) ≠ 1 :=
      @power_ne_one 5066867419 2 ((5066867419-1)/2267) [false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8663 : (2 : ZMod 5066867419)^((5066867419-1)/8663) ≠ 1 :=
      @power_ne_one 5066867419 2 ((5066867419-1)/8663) [false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime43,h43,prime2267,h2267,prime8663,h8663,True.intro⟩

theorem prime5066911211 : Nat.Prime 5066911211 := by
  apply prime_of_checked 5066911211 2 [2,5,506691121] (by decide +kernel)
  · exact @power_one 5066911211 2 (5066911211-1) [false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5066911211)^((5066911211-1)/2) ≠ 1 :=
      @power_ne_one 5066911211 2 ((5066911211-1)/2) [true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5066911211)^((5066911211-1)/5) ≠ 1 :=
      @power_ne_one 5066911211 2 ((5066911211-1)/5) [false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h506691121 : (2 : ZMod 5066911211)^((5066911211-1)/506691121) ≠ 1 :=
      @power_ne_one 5066911211 2 ((5066911211-1)/506691121) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime506691121,h506691121,True.intro⟩

theorem prime5073590779 : Nat.Prime 5073590779 := by
  apply prime_of_checked 5073590779 2 [2,3,845598463] (by decide +kernel)
  · exact @power_one 5073590779 2 (5073590779-1) [false,true,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5073590779)^((5073590779-1)/2) ≠ 1 :=
      @power_ne_one 5073590779 2 ((5073590779-1)/2) [true,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5073590779)^((5073590779-1)/3) ≠ 1 :=
      @power_ne_one 5073590779 2 ((5073590779-1)/3) [false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h845598463 : (2 : ZMod 5073590779)^((5073590779-1)/845598463) ≠ 1 :=
      @power_ne_one 5073590779 2 ((5073590779-1)/845598463) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime845598463,h845598463,True.intro⟩

theorem prime5088149119 : Nat.Prime 5088149119 := by
  apply prime_of_checked 5088149119 3 [2,3,3,13,19,41,103,271] (by decide +kernel)
  · exact @power_one 5088149119 3 (5088149119-1) [false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5088149119)^((5088149119-1)/2) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/2) [true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5088149119)^((5088149119-1)/3) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/3) [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 5088149119)^((5088149119-1)/13) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/13) [false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 5088149119)^((5088149119-1)/19) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/19) [false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 5088149119)^((5088149119-1)/41) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/41) [false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 5088149119)^((5088149119-1)/103) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/103) [false,true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (3 : ZMod 5088149119)^((5088149119-1)/271) ≠ 1 :=
      @power_ne_one 5088149119 3 ((5088149119-1)/271) [false,true,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime19,h19,prime41,h41,prime103,h103,prime271,h271,True.intro⟩

theorem prime5088521131 : Nat.Prime 5088521131 := by
  apply prime_of_checked 5088521131 18 [2,3,5,7,7,11,137,2297] (by decide +kernel)
  · exact @power_one 5088521131 18 (5088521131-1) [false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (18 : ZMod 5088521131)^((5088521131-1)/2) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/2) [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (18 : ZMod 5088521131)^((5088521131-1)/3) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/3) [false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (18 : ZMod 5088521131)^((5088521131-1)/5) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/5) [false,true,false,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (18 : ZMod 5088521131)^((5088521131-1)/7) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/7) [false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (18 : ZMod 5088521131)^((5088521131-1)/11) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/11) [false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (18 : ZMod 5088521131)^((5088521131-1)/137) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/137) [false,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2297 : (18 : ZMod 5088521131)^((5088521131-1)/2297) ≠ 1 :=
      @power_ne_one 5088521131 18 ((5088521131-1)/2297) [false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime11,h11,prime137,h137,prime2297,h2297,True.intro⟩

theorem prime5091673673 : Nat.Prime 5091673673 := by
  apply prime_of_checked 5091673673 3 [2,2,2,17,17,677,3253] (by decide +kernel)
  · exact @power_one 5091673673 3 (5091673673-1) [false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5091673673)^((5091673673-1)/2) ≠ 1 :=
      @power_ne_one 5091673673 3 ((5091673673-1)/2) [false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 5091673673)^((5091673673-1)/17) ≠ 1 :=
      @power_ne_one 5091673673 3 ((5091673673-1)/17) [false,false,false,true,false,false,true,true,true,false,false,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h677 : (3 : ZMod 5091673673)^((5091673673-1)/677) ≠ 1 :=
      @power_ne_one 5091673673 3 ((5091673673-1)/677) [false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3253 : (3 : ZMod 5091673673)^((5091673673-1)/3253) ≠ 1 :=
      @power_ne_one 5091673673 3 ((5091673673-1)/3253) [false,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime17,h17,prime677,h677,prime3253,h3253,True.intro⟩

theorem prime5091673681 : Nat.Prime 5091673681 := by
  apply prime_of_checked 5091673681 14 [2,2,2,2,3,3,5,7071769] (by decide +kernel)
  · exact @power_one 5091673681 14 (5091673681-1) [false,false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 5091673681)^((5091673681-1)/2) ≠ 1 :=
      @power_ne_one 5091673681 14 ((5091673681-1)/2) [false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 5091673681)^((5091673681-1)/3) ≠ 1 :=
      @power_ne_one 5091673681 14 ((5091673681-1)/3) [false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 5091673681)^((5091673681-1)/5) ≠ 1 :=
      @power_ne_one 5091673681 14 ((5091673681-1)/5) [false,false,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7071769 : (14 : ZMod 5091673681)^((5091673681-1)/7071769) ≠ 1 :=
      @power_ne_one 5091673681 14 ((5091673681-1)/7071769) [false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7071769,h7071769,True.intro⟩

theorem prime5095197641 : Nat.Prime 5095197641 := by
  apply prime_of_checked 5095197641 3 [2,2,2,5,13,9798457] (by decide +kernel)
  · exact @power_one 5095197641 3 (5095197641-1) [false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5095197641)^((5095197641-1)/2) ≠ 1 :=
      @power_ne_one 5095197641 3 ((5095197641-1)/2) [false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 5095197641)^((5095197641-1)/5) ≠ 1 :=
      @power_ne_one 5095197641 3 ((5095197641-1)/5) [false,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 5095197641)^((5095197641-1)/13) ≠ 1 :=
      @power_ne_one 5095197641 3 ((5095197641-1)/13) [false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h9798457 : (3 : ZMod 5095197641)^((5095197641-1)/9798457) ≠ 1 :=
      @power_ne_one 5095197641 3 ((5095197641-1)/9798457) [false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime13,h13,prime9798457,h9798457,True.intro⟩

theorem prime5095197649 : Nat.Prime 5095197649 := by
  apply prime_of_checked 5095197649 7 [2,2,2,2,3,3,3,887,13297] (by decide +kernel)
  · exact @power_one 5095197649 7 (5095197649-1) [false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5095197649)^((5095197649-1)/2) ≠ 1 :=
      @power_ne_one 5095197649 7 ((5095197649-1)/2) [false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5095197649)^((5095197649-1)/3) ≠ 1 :=
      @power_ne_one 5095197649 7 ((5095197649-1)/3) [false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h887 : (7 : ZMod 5095197649)^((5095197649-1)/887) ≠ 1 :=
      @power_ne_one 5095197649 7 ((5095197649-1)/887) [false,false,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13297 : (7 : ZMod 5095197649)^((5095197649-1)/13297) ≠ 1 :=
      @power_ne_one 5095197649 7 ((5095197649-1)/13297) [false,false,false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime887,h887,prime13297,h13297,True.intro⟩

theorem prime5097745643 : Nat.Prime 5097745643 := by
  apply prime_of_checked 5097745643 2 [2,11,149,229,6791] (by decide +kernel)
  · exact @power_one 5097745643 2 (5097745643-1) [false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5097745643)^((5097745643-1)/2) ≠ 1 :=
      @power_ne_one 5097745643 2 ((5097745643-1)/2) [true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 5097745643)^((5097745643-1)/11) ≠ 1 :=
      @power_ne_one 5097745643 2 ((5097745643-1)/11) [false,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 5097745643)^((5097745643-1)/149) ≠ 1 :=
      @power_ne_one 5097745643 2 ((5097745643-1)/149) [false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 5097745643)^((5097745643-1)/229) ≠ 1 :=
      @power_ne_one 5097745643 2 ((5097745643-1)/229) [false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6791 : (2 : ZMod 5097745643)^((5097745643-1)/6791) ≠ 1 :=
      @power_ne_one 5097745643 2 ((5097745643-1)/6791) [false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime149,h149,prime229,h229,prime6791,h6791,True.intro⟩

theorem prime5097748219 : Nat.Prime 5097748219 := by
  apply prime_of_checked 5097748219 2 [2,3,849624703] (by decide +kernel)
  · exact @power_one 5097748219 2 (5097748219-1) [false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5097748219)^((5097748219-1)/2) ≠ 1 :=
      @power_ne_one 5097748219 2 ((5097748219-1)/2) [true,false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5097748219)^((5097748219-1)/3) ≠ 1 :=
      @power_ne_one 5097748219 2 ((5097748219-1)/3) [false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h849624703 : (2 : ZMod 5097748219)^((5097748219-1)/849624703) ≠ 1 :=
      @power_ne_one 5097748219 2 ((5097748219-1)/849624703) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime849624703,h849624703,True.intro⟩

theorem prime5097748651 : Nat.Prime 5097748651 := by
  apply prime_of_checked 5097748651 2 [2,3,5,5,61,467,1193] (by decide +kernel)
  · exact @power_one 5097748651 2 (5097748651-1) [false,true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5097748651)^((5097748651-1)/2) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/2) [true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5097748651)^((5097748651-1)/3) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/3) [false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5097748651)^((5097748651-1)/5) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/5) [false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 5097748651)^((5097748651-1)/61) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/61) [false,true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h467 : (2 : ZMod 5097748651)^((5097748651-1)/467) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/467) [false,true,true,true,false,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1193 : (2 : ZMod 5097748651)^((5097748651-1)/1193) ≠ 1 :=
      @power_ne_one 5097748651 2 ((5097748651-1)/1193) [false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime61,h61,prime467,h467,prime1193,h1193,True.intro⟩

theorem prime5100299093 : Nat.Prime 5100299093 := by
  apply prime_of_checked 5100299093 2 [2,2,7,79,911,2531] (by decide +kernel)
  · exact @power_one 5100299093 2 (5100299093-1) [false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5100299093)^((5100299093-1)/2) ≠ 1 :=
      @power_ne_one 5100299093 2 ((5100299093-1)/2) [false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 5100299093)^((5100299093-1)/7) ≠ 1 :=
      @power_ne_one 5100299093 2 ((5100299093-1)/7) [false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 5100299093)^((5100299093-1)/79) ≠ 1 :=
      @power_ne_one 5100299093 2 ((5100299093-1)/79) [false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h911 : (2 : ZMod 5100299093)^((5100299093-1)/911) ≠ 1 :=
      @power_ne_one 5100299093 2 ((5100299093-1)/911) [false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2531 : (2 : ZMod 5100299093)^((5100299093-1)/2531) ≠ 1 :=
      @power_ne_one 5100299093 2 ((5100299093-1)/2531) [false,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime79,h79,prime911,h911,prime2531,h2531,True.intro⟩

theorem prime5103430811 : Nat.Prime 5103430811 := by
  apply prime_of_checked 5103430811 2 [2,5,79,6460039] (by decide +kernel)
  · exact @power_one 5103430811 2 (5103430811-1) [false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5103430811)^((5103430811-1)/2) ≠ 1 :=
      @power_ne_one 5103430811 2 ((5103430811-1)/2) [true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5103430811)^((5103430811-1)/5) ≠ 1 :=
      @power_ne_one 5103430811 2 ((5103430811-1)/5) [false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 5103430811)^((5103430811-1)/79) ≠ 1 :=
      @power_ne_one 5103430811 2 ((5103430811-1)/79) [false,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6460039 : (2 : ZMod 5103430811)^((5103430811-1)/6460039) ≠ 1 :=
      @power_ne_one 5103430811 2 ((5103430811-1)/6460039) [false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime79,h79,prime6460039,h6460039,True.intro⟩

theorem prime5105926939 : Nat.Prime 5105926939 := by
  apply prime_of_checked 5105926939 2 [2,3,7,1109,109621] (by decide +kernel)
  · exact @power_one 5105926939 2 (5105926939-1) [false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5105926939)^((5105926939-1)/2) ≠ 1 :=
      @power_ne_one 5105926939 2 ((5105926939-1)/2) [true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5105926939)^((5105926939-1)/3) ≠ 1 :=
      @power_ne_one 5105926939 2 ((5105926939-1)/3) [false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 5105926939)^((5105926939-1)/7) ≠ 1 :=
      @power_ne_one 5105926939 2 ((5105926939-1)/7) [false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1109 : (2 : ZMod 5105926939)^((5105926939-1)/1109) ≠ 1 :=
      @power_ne_one 5105926939 2 ((5105926939-1)/1109) [false,true,false,false,true,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109621 : (2 : ZMod 5105926939)^((5105926939-1)/109621) ≠ 1 :=
      @power_ne_one 5105926939 2 ((5105926939-1)/109621) [false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime1109,h1109,prime109621,h109621,True.intro⟩

theorem prime5105984269 : Nat.Prime 5105984269 := by
  apply prime_of_checked 5105984269 6 [2,2,3,7,11,23,240259] (by decide +kernel)
  · exact @power_one 5105984269 6 (5105984269-1) [false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5105984269)^((5105984269-1)/2) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/2) [false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5105984269)^((5105984269-1)/3) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/3) [false,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 5105984269)^((5105984269-1)/7) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/7) [false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 5105984269)^((5105984269-1)/11) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/11) [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 5105984269)^((5105984269-1)/23) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/23) [false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h240259 : (6 : ZMod 5105984269)^((5105984269-1)/240259) ≠ 1 :=
      @power_ne_one 5105984269 6 ((5105984269-1)/240259) [false,false,true,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime23,h23,prime240259,h240259,True.intro⟩

theorem prime5106001603 : Nat.Prime 5106001603 := by
  apply prime_of_checked 5106001603 2 [2,3,13,2963,22093] (by decide +kernel)
  · exact @power_one 5106001603 2 (5106001603-1) [false,true,false,false,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5106001603)^((5106001603-1)/2) ≠ 1 :=
      @power_ne_one 5106001603 2 ((5106001603-1)/2) [true,false,false,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5106001603)^((5106001603-1)/3) ≠ 1 :=
      @power_ne_one 5106001603 2 ((5106001603-1)/3) [false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 5106001603)^((5106001603-1)/13) ≠ 1 :=
      @power_ne_one 5106001603 2 ((5106001603-1)/13) [false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2963 : (2 : ZMod 5106001603)^((5106001603-1)/2963) ≠ 1 :=
      @power_ne_one 5106001603 2 ((5106001603-1)/2963) [false,true,true,false,true,true,true,false,true,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h22093 : (2 : ZMod 5106001603)^((5106001603-1)/22093) ≠ 1 :=
      @power_ne_one 5106001603 2 ((5106001603-1)/22093) [false,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime2963,h2963,prime22093,h22093,True.intro⟩

theorem prime5106001963 : Nat.Prime 5106001963 := by
  apply prime_of_checked 5106001963 2 [2,3,851000327] (by decide +kernel)
  · exact @power_one 5106001963 2 (5106001963-1) [false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5106001963)^((5106001963-1)/2) ≠ 1 :=
      @power_ne_one 5106001963 2 ((5106001963-1)/2) [true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5106001963)^((5106001963-1)/3) ≠ 1 :=
      @power_ne_one 5106001963 2 ((5106001963-1)/3) [false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h851000327 : (2 : ZMod 5106001963)^((5106001963-1)/851000327) ≠ 1 :=
      @power_ne_one 5106001963 2 ((5106001963-1)/851000327) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime851000327,h851000327,True.intro⟩

theorem prime5106604033 : Nat.Prime 5106604033 := by
  apply prime_of_checked 5106604033 5 [2,2,2,2,2,2,2,2,2,2,2,3,3,277051] (by decide +kernel)
  · exact @power_one 5106604033 5 (5106604033-1) [false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5106604033)^((5106604033-1)/2) ≠ 1 :=
      @power_ne_one 5106604033 5 ((5106604033-1)/2) [false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5106604033)^((5106604033-1)/3) ≠ 1 :=
      @power_ne_one 5106604033 5 ((5106604033-1)/3) [false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h277051 : (5 : ZMod 5106604033)^((5106604033-1)/277051) ≠ 1 :=
      @power_ne_one 5106604033 5 ((5106604033-1)/277051) [false,false,false,false,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime277051,h277051,True.intro⟩

theorem prime5109012313 : Nat.Prime 5109012313 := by
  apply prime_of_checked 5109012313 7 [2,2,2,3,17,12522089] (by decide +kernel)
  · exact @power_one 5109012313 7 (5109012313-1) [false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5109012313)^((5109012313-1)/2) ≠ 1 :=
      @power_ne_one 5109012313 7 ((5109012313-1)/2) [false,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5109012313)^((5109012313-1)/3) ≠ 1 :=
      @power_ne_one 5109012313 7 ((5109012313-1)/3) [false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 5109012313)^((5109012313-1)/17) ≠ 1 :=
      @power_ne_one 5109012313 7 ((5109012313-1)/17) [false,false,false,true,true,false,true,true,true,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12522089 : (7 : ZMod 5109012313)^((5109012313-1)/12522089) ≠ 1 :=
      @power_ne_one 5109012313 7 ((5109012313-1)/12522089) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime12522089,h12522089,True.intro⟩

theorem prime5109100153 : Nat.Prime 5109100153 := by
  apply prime_of_checked 5109100153 7 [2,2,2,3,13,19,19,45361] (by decide +kernel)
  · exact @power_one 5109100153 7 (5109100153-1) [false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5109100153)^((5109100153-1)/2) ≠ 1 :=
      @power_ne_one 5109100153 7 ((5109100153-1)/2) [false,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5109100153)^((5109100153-1)/3) ≠ 1 :=
      @power_ne_one 5109100153 7 ((5109100153-1)/3) [false,false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 5109100153)^((5109100153-1)/13) ≠ 1 :=
      @power_ne_one 5109100153 7 ((5109100153-1)/13) [false,false,false,true,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 5109100153)^((5109100153-1)/19) ≠ 1 :=
      @power_ne_one 5109100153 7 ((5109100153-1)/19) [false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45361 : (7 : ZMod 5109100153)^((5109100153-1)/45361) ≠ 1 :=
      @power_ne_one 5109100153 7 ((5109100153-1)/45361) [false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime19,h19,prime19,h19,prime45361,h45361,True.intro⟩

theorem prime5109146521 : Nat.Prime 5109146521 := by
  apply prime_of_checked 5109146521 7 [2,2,2,3,5,42576221] (by decide +kernel)
  · exact @power_one 5109146521 7 (5109146521-1) [false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5109146521)^((5109146521-1)/2) ≠ 1 :=
      @power_ne_one 5109146521 7 ((5109146521-1)/2) [false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5109146521)^((5109146521-1)/3) ≠ 1 :=
      @power_ne_one 5109146521 7 ((5109146521-1)/3) [false,false,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5109146521)^((5109146521-1)/5) ≠ 1 :=
      @power_ne_one 5109146521 7 ((5109146521-1)/5) [false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h42576221 : (7 : ZMod 5109146521)^((5109146521-1)/42576221) ≠ 1 :=
      @power_ne_one 5109146521 7 ((5109146521-1)/42576221) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime42576221,h42576221,True.intro⟩

theorem prime5109154273 : Nat.Prime 5109154273 := by
  apply prime_of_checked 5109154273 5 [2,2,2,2,2,3,3,3,5913373] (by decide +kernel)
  · exact @power_one 5109154273 5 (5109154273-1) [false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5109154273)^((5109154273-1)/2) ≠ 1 :=
      @power_ne_one 5109154273 5 ((5109154273-1)/2) [false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5109154273)^((5109154273-1)/3) ≠ 1 :=
      @power_ne_one 5109154273 5 ((5109154273-1)/3) [false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5913373 : (5 : ZMod 5109154273)^((5109154273-1)/5913373) ≠ 1 :=
      @power_ne_one 5109154273 5 ((5109154273-1)/5913373) [false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5913373,h5913373,True.intro⟩

theorem prime5109154417 : Nat.Prime 5109154417 := by
  apply prime_of_checked 5109154417 5 [2,2,2,2,3,3,19,997,1873] (by decide +kernel)
  · exact @power_one 5109154417 5 (5109154417-1) [false,false,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5109154417)^((5109154417-1)/2) ≠ 1 :=
      @power_ne_one 5109154417 5 ((5109154417-1)/2) [false,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5109154417)^((5109154417-1)/3) ≠ 1 :=
      @power_ne_one 5109154417 5 ((5109154417-1)/3) [false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 5109154417)^((5109154417-1)/19) ≠ 1 :=
      @power_ne_one 5109154417 5 ((5109154417-1)/19) [false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h997 : (5 : ZMod 5109154417)^((5109154417-1)/997) ≠ 1 :=
      @power_ne_one 5109154417 5 ((5109154417-1)/997) [false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1873 : (5 : ZMod 5109154417)^((5109154417-1)/1873) ≠ 1 :=
      @power_ne_one 5109154417 5 ((5109154417-1)/1873) [false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime997,h997,prime1873,h1873,True.intro⟩

theorem prime5109296587 : Nat.Prime 5109296587 := by
  apply prime_of_checked 5109296587 5 [2,3,17,47,67,15907] (by decide +kernel)
  · exact @power_one 5109296587 5 (5109296587-1) [false,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5109296587)^((5109296587-1)/2) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/2) [true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5109296587)^((5109296587-1)/3) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/3) [false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 5109296587)^((5109296587-1)/17) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/17) [false,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 5109296587)^((5109296587-1)/47) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/47) [false,true,true,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 5109296587)^((5109296587-1)/67) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/67) [false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15907 : (5 : ZMod 5109296587)^((5109296587-1)/15907) ≠ 1 :=
      @power_ne_one 5109296587 5 ((5109296587-1)/15907) [false,true,true,true,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime47,h47,prime67,h67,prime15907,h15907,True.intro⟩

theorem prime5109932209 : Nat.Prime 5109932209 := by
  apply prime_of_checked 5109932209 13 [2,2,2,2,3,109,976669] (by decide +kernel)
  · exact @power_one 5109932209 13 (5109932209-1) [false,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 5109932209)^((5109932209-1)/2) ≠ 1 :=
      @power_ne_one 5109932209 13 ((5109932209-1)/2) [false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 5109932209)^((5109932209-1)/3) ≠ 1 :=
      @power_ne_one 5109932209 13 ((5109932209-1)/3) [false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (13 : ZMod 5109932209)^((5109932209-1)/109) ≠ 1 :=
      @power_ne_one 5109932209 13 ((5109932209-1)/109) [false,false,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h976669 : (13 : ZMod 5109932209)^((5109932209-1)/976669) ≠ 1 :=
      @power_ne_one 5109932209 13 ((5109932209-1)/976669) [false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime109,h109,prime976669,h976669,True.intro⟩

theorem prime5110117657 : Nat.Prime 5110117657 := by
  apply prime_of_checked 5110117657 10 [2,2,2,3,7,37,41,20051] (by decide +kernel)
  · exact @power_one 5110117657 10 (5110117657-1) [false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5110117657)^((5110117657-1)/2) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/2) [false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5110117657)^((5110117657-1)/3) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/3) [false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 5110117657)^((5110117657-1)/7) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/7) [false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (10 : ZMod 5110117657)^((5110117657-1)/37) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/37) [false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (10 : ZMod 5110117657)^((5110117657-1)/41) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/41) [false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h20051 : (10 : ZMod 5110117657)^((5110117657-1)/20051) ≠ 1 :=
      @power_ne_one 5110117657 10 ((5110117657-1)/20051) [false,false,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime37,h37,prime41,h41,prime20051,h20051,True.intro⟩

theorem prime5110126027 : Nat.Prime 5110126027 := by
  apply prime_of_checked 5110126027 2 [2,3,71,619,19379] (by decide +kernel)
  · exact @power_one 5110126027 2 (5110126027-1) [false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5110126027)^((5110126027-1)/2) ≠ 1 :=
      @power_ne_one 5110126027 2 ((5110126027-1)/2) [true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5110126027)^((5110126027-1)/3) ≠ 1 :=
      @power_ne_one 5110126027 2 ((5110126027-1)/3) [false,true,true,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 5110126027)^((5110126027-1)/71) ≠ 1 :=
      @power_ne_one 5110126027 2 ((5110126027-1)/71) [false,true,true,false,false,true,true,true,false,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h619 : (2 : ZMod 5110126027)^((5110126027-1)/619) ≠ 1 :=
      @power_ne_one 5110126027 2 ((5110126027-1)/619) [false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19379 : (2 : ZMod 5110126027)^((5110126027-1)/19379) ≠ 1 :=
      @power_ne_one 5110126027 2 ((5110126027-1)/19379) [false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime71,h71,prime619,h619,prime19379,h19379,True.intro⟩

theorem prime5110128593 : Nat.Prime 5110128593 := by
  apply prime_of_checked 5110128593 3 [2,2,2,2,23,67,207257] (by decide +kernel)
  · exact @power_one 5110128593 3 (5110128593-1) [false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5110128593)^((5110128593-1)/2) ≠ 1 :=
      @power_ne_one 5110128593 3 ((5110128593-1)/2) [false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 5110128593)^((5110128593-1)/23) ≠ 1 :=
      @power_ne_one 5110128593 3 ((5110128593-1)/23) [false,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 5110128593)^((5110128593-1)/67) ≠ 1 :=
      @power_ne_one 5110128593 3 ((5110128593-1)/67) [false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h207257 : (3 : ZMod 5110128593)^((5110128593-1)/207257) ≠ 1 :=
      @power_ne_one 5110128593 3 ((5110128593-1)/207257) [false,false,false,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime23,h23,prime67,h67,prime207257,h207257,True.intro⟩

theorem prime5110479967 : Nat.Prime 5110479967 := by
  apply prime_of_checked 5110479967 3 [2,3,919,926819] (by decide +kernel)
  · exact @power_one 5110479967 3 (5110479967-1) [false,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5110479967)^((5110479967-1)/2) ≠ 1 :=
      @power_ne_one 5110479967 3 ((5110479967-1)/2) [true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5110479967)^((5110479967-1)/3) ≠ 1 :=
      @power_ne_one 5110479967 3 ((5110479967-1)/3) [false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h919 : (3 : ZMod 5110479967)^((5110479967-1)/919) ≠ 1 :=
      @power_ne_one 5110479967 3 ((5110479967-1)/919) [false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h926819 : (3 : ZMod 5110479967)^((5110479967-1)/926819) ≠ 1 :=
      @power_ne_one 5110479967 3 ((5110479967-1)/926819) [false,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime919,h919,prime926819,h926819,True.intro⟩

theorem prime5110479991 : Nat.Prime 5110479991 := by
  apply prime_of_checked 5110479991 7 [2,3,3,5,7,7,11,17,6197] (by decide +kernel)
  · exact @power_one 5110479991 7 (5110479991-1) [false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5110479991)^((5110479991-1)/2) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/2) [true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5110479991)^((5110479991-1)/3) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/3) [false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5110479991)^((5110479991-1)/5) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/5) [false,true,true,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 5110479991)^((5110479991-1)/7) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/7) [false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 5110479991)^((5110479991-1)/11) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/11) [false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 5110479991)^((5110479991-1)/17) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/17) [false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6197 : (7 : ZMod 5110479991)^((5110479991-1)/6197) ≠ 1 :=
      @power_ne_one 5110479991 7 ((5110479991-1)/6197) [false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime11,h11,prime17,h17,prime6197,h6197,True.intro⟩

theorem prime5111331587 : Nat.Prime 5111331587 := by
  apply prime_of_checked 5111331587 2 [2,26119,97847] (by decide +kernel)
  · exact @power_one 5111331587 2 (5111331587-1) [false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111331587)^((5111331587-1)/2) ≠ 1 :=
      @power_ne_one 5111331587 2 ((5111331587-1)/2) [true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26119 : (2 : ZMod 5111331587)^((5111331587-1)/26119) ≠ 1 :=
      @power_ne_one 5111331587 2 ((5111331587-1)/26119) [false,true,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97847 : (2 : ZMod 5111331587)^((5111331587-1)/97847) ≠ 1 :=
      @power_ne_one 5111331587 2 ((5111331587-1)/97847) [false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime26119,h26119,prime97847,h97847,True.intro⟩

theorem prime5111332687 : Nat.Prime 5111332687 := by
  apply prime_of_checked 5111332687 6 [2,3,3,3,43,653,3371] (by decide +kernel)
  · exact @power_one 5111332687 6 (5111332687-1) [false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5111332687)^((5111332687-1)/2) ≠ 1 :=
      @power_ne_one 5111332687 6 ((5111332687-1)/2) [true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5111332687)^((5111332687-1)/3) ≠ 1 :=
      @power_ne_one 5111332687 6 ((5111332687-1)/3) [false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 5111332687)^((5111332687-1)/43) ≠ 1 :=
      @power_ne_one 5111332687 6 ((5111332687-1)/43) [false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h653 : (6 : ZMod 5111332687)^((5111332687-1)/653) ≠ 1 :=
      @power_ne_one 5111332687 6 ((5111332687-1)/653) [false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3371 : (6 : ZMod 5111332687)^((5111332687-1)/3371) ≠ 1 :=
      @power_ne_one 5111332687 6 ((5111332687-1)/3371) [false,true,false,true,false,true,true,true,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime43,h43,prime653,h653,prime3371,h3371,True.intro⟩

theorem prime5111332739 : Nat.Prime 5111332739 := by
  apply prime_of_checked 5111332739 2 [2,2555666369] (by decide +kernel)
  · exact @power_one 5111332739 2 (5111332739-1) [false,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111332739)^((5111332739-1)/2) ≠ 1 :=
      @power_ne_one 5111332739 2 ((5111332739-1)/2) [true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2555666369 : (2 : ZMod 5111332739)^((5111332739-1)/2555666369) ≠ 1 :=
      @power_ne_one 5111332739 2 ((5111332739-1)/2555666369) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2555666369,h2555666369,True.intro⟩

theorem prime5111508433 : Nat.Prime 5111508433 := by
  apply prime_of_checked 5111508433 5 [2,2,2,2,3,3313,32143] (by decide +kernel)
  · exact @power_one 5111508433 5 (5111508433-1) [false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5111508433)^((5111508433-1)/2) ≠ 1 :=
      @power_ne_one 5111508433 5 ((5111508433-1)/2) [false,false,false,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5111508433)^((5111508433-1)/3) ≠ 1 :=
      @power_ne_one 5111508433 5 ((5111508433-1)/3) [false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3313 : (5 : ZMod 5111508433)^((5111508433-1)/3313) ≠ 1 :=
      @power_ne_one 5111508433 5 ((5111508433-1)/3313) [false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h32143 : (5 : ZMod 5111508433)^((5111508433-1)/32143) ≠ 1 :=
      @power_ne_one 5111508433 5 ((5111508433-1)/32143) [false,false,false,false,true,true,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3313,h3313,prime32143,h32143,True.intro⟩

end A154258.ThreePrime71503
