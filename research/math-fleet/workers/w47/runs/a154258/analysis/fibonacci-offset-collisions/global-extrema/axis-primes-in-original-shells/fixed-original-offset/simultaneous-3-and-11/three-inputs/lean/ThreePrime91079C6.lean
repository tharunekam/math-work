import Mathlib
import ThreePrime91079C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime316133 : Nat.Prime 316133 := by
  apply prime_of_checked 316133 2 [2,2,17,4649] (by decide +kernel)
  · exact @power_one 316133 2 (316133-1) [false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 316133)^((316133-1)/2) ≠ 1 :=
      @power_ne_one 316133 2 ((316133-1)/2) [false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 316133)^((316133-1)/17) ≠ 1 :=
      @power_ne_one 316133 2 ((316133-1)/17) [false,false,true,false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4649 : (2 : ZMod 316133)^((316133-1)/4649) ≠ 1 :=
      @power_ne_one 316133 2 ((316133-1)/4649) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime4649,h4649,True.intro⟩

theorem prime331153 : Nat.Prime 331153 := by
  apply prime_of_checked 331153 5 [2,2,2,2,3,6899] (by decide +kernel)
  · exact @power_one 331153 5 (331153-1) [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 331153)^((331153-1)/2) ≠ 1 :=
      @power_ne_one 331153 5 ((331153-1)/2) [false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 331153)^((331153-1)/3) ≠ 1 :=
      @power_ne_one 331153 5 ((331153-1)/3) [false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6899 : (5 : ZMod 331153)^((331153-1)/6899) ≠ 1 :=
      @power_ne_one 331153 5 ((331153-1)/6899) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime6899,h6899,True.intro⟩

theorem prime381019 : Nat.Prime 381019 := by
  apply prime_of_checked 381019 2 [2,3,11,23,251] (by decide +kernel)
  · exact @power_one 381019 2 (381019-1) [false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 381019)^((381019-1)/2) ≠ 1 :=
      @power_ne_one 381019 2 ((381019-1)/2) [true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 381019)^((381019-1)/3) ≠ 1 :=
      @power_ne_one 381019 2 ((381019-1)/3) [false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 381019)^((381019-1)/11) ≠ 1 :=
      @power_ne_one 381019 2 ((381019-1)/11) [false,true,true,true,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 381019)^((381019-1)/23) ≠ 1 :=
      @power_ne_one 381019 2 ((381019-1)/23) [false,true,true,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (2 : ZMod 381019)^((381019-1)/251) ≠ 1 :=
      @power_ne_one 381019 2 ((381019-1)/251) [false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime23,h23,prime251,h251,True.intro⟩

theorem prime390077 : Nat.Prime 390077 := by
  apply prime_of_checked 390077 2 [2,2,113,863] (by decide +kernel)
  · exact @power_one 390077 2 (390077-1) [false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 390077)^((390077-1)/2) ≠ 1 :=
      @power_ne_one 390077 2 ((390077-1)/2) [false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 390077)^((390077-1)/113) ≠ 1 :=
      @power_ne_one 390077 2 ((390077-1)/113) [false,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h863 : (2 : ZMod 390077)^((390077-1)/863) ≠ 1 :=
      @power_ne_one 390077 2 ((390077-1)/863) [false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime113,h113,prime863,h863,True.intro⟩

theorem prime509947 : Nat.Prime 509947 := by
  apply prime_of_checked 509947 2 [2,3,84991] (by decide +kernel)
  · exact @power_one 509947 2 (509947-1) [false,true,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 509947)^((509947-1)/2) ≠ 1 :=
      @power_ne_one 509947 2 ((509947-1)/2) [true,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 509947)^((509947-1)/3) ≠ 1 :=
      @power_ne_one 509947 2 ((509947-1)/3) [false,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h84991 : (2 : ZMod 509947)^((509947-1)/84991) ≠ 1 :=
      @power_ne_one 509947 2 ((509947-1)/84991) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime84991,h84991,True.intro⟩

theorem prime557759 : Nat.Prime 557759 := by
  apply prime_of_checked 557759 11 [2,278879] (by decide +kernel)
  · exact @power_one 557759 11 (557759-1) [false,true,true,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 557759)^((557759-1)/2) ≠ 1 :=
      @power_ne_one 557759 11 ((557759-1)/2) [true,true,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h278879 : (11 : ZMod 557759)^((557759-1)/278879) ≠ 1 :=
      @power_ne_one 557759 11 ((557759-1)/278879) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime278879,h278879,True.intro⟩

theorem prime567209 : Nat.Prime 567209 := by
  apply prime_of_checked 567209 3 [2,2,2,70901] (by decide +kernel)
  · exact @power_one 567209 3 (567209-1) [false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 567209)^((567209-1)/2) ≠ 1 :=
      @power_ne_one 567209 3 ((567209-1)/2) [false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h70901 : (3 : ZMod 567209)^((567209-1)/70901) ≠ 1 :=
      @power_ne_one 567209 3 ((567209-1)/70901) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime70901,h70901,True.intro⟩

theorem prime582013 : Nat.Prime 582013 := by
  apply prime_of_checked 582013 2 [2,2,3,3,3,17,317] (by decide +kernel)
  · exact @power_one 582013 2 (582013-1) [false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 582013)^((582013-1)/2) ≠ 1 :=
      @power_ne_one 582013 2 ((582013-1)/2) [false,true,true,true,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 582013)^((582013-1)/3) ≠ 1 :=
      @power_ne_one 582013 2 ((582013-1)/3) [false,false,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 582013)^((582013-1)/17) ≠ 1 :=
      @power_ne_one 582013 2 ((582013-1)/17) [false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (2 : ZMod 582013)^((582013-1)/317) ≠ 1 :=
      @power_ne_one 582013 2 ((582013-1)/317) [false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime17,h17,prime317,h317,True.intro⟩

theorem prime782519 : Nat.Prime 782519 := by
  apply prime_of_checked 782519 11 [2,11,35569] (by decide +kernel)
  · exact @power_one 782519 11 (782519-1) [false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 782519)^((782519-1)/2) ≠ 1 :=
      @power_ne_one 782519 11 ((782519-1)/2) [true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 782519)^((782519-1)/11) ≠ 1 :=
      @power_ne_one 782519 11 ((782519-1)/11) [false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h35569 : (11 : ZMod 782519)^((782519-1)/35569) ≠ 1 :=
      @power_ne_one 782519 11 ((782519-1)/35569) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime35569,h35569,True.intro⟩

theorem prime955267 : Nat.Prime 955267 := by
  apply prime_of_checked 955267 2 [2,3,13,37,331] (by decide +kernel)
  · exact @power_one 955267 2 (955267-1) [false,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 955267)^((955267-1)/2) ≠ 1 :=
      @power_ne_one 955267 2 ((955267-1)/2) [true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 955267)^((955267-1)/3) ≠ 1 :=
      @power_ne_one 955267 2 ((955267-1)/3) [false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 955267)^((955267-1)/13) ≠ 1 :=
      @power_ne_one 955267 2 ((955267-1)/13) [false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 955267)^((955267-1)/37) ≠ 1 :=
      @power_ne_one 955267 2 ((955267-1)/37) [false,true,false,true,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h331 : (2 : ZMod 955267)^((955267-1)/331) ≠ 1 :=
      @power_ne_one 955267 2 ((955267-1)/331) [false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime37,h37,prime331,h331,True.intro⟩

theorem prime1065643 : Nat.Prime 1065643 := by
  apply prime_of_checked 1065643 3 [2,3,97,1831] (by decide +kernel)
  · exact @power_one 1065643 3 (1065643-1) [false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1065643)^((1065643-1)/2) ≠ 1 :=
      @power_ne_one 1065643 3 ((1065643-1)/2) [true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1065643)^((1065643-1)/3) ≠ 1 :=
      @power_ne_one 1065643 3 ((1065643-1)/3) [false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 1065643)^((1065643-1)/97) ≠ 1 :=
      @power_ne_one 1065643 3 ((1065643-1)/97) [false,true,false,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1831 : (3 : ZMod 1065643)^((1065643-1)/1831) ≠ 1 :=
      @power_ne_one 1065643 3 ((1065643-1)/1831) [false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime97,h97,prime1831,h1831,True.intro⟩

theorem prime1139473 : Nat.Prime 1139473 := by
  apply prime_of_checked 1139473 5 [2,2,2,2,3,3,41,193] (by decide +kernel)
  · exact @power_one 1139473 5 (1139473-1) [false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1139473)^((1139473-1)/2) ≠ 1 :=
      @power_ne_one 1139473 5 ((1139473-1)/2) [false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1139473)^((1139473-1)/3) ≠ 1 :=
      @power_ne_one 1139473 5 ((1139473-1)/3) [false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 1139473)^((1139473-1)/41) ≠ 1 :=
      @power_ne_one 1139473 5 ((1139473-1)/41) [false,false,false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (5 : ZMod 1139473)^((1139473-1)/193) ≠ 1 :=
      @power_ne_one 1139473 5 ((1139473-1)/193) [false,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime41,h41,prime193,h193,True.intro⟩

theorem prime1227491 : Nat.Prime 1227491 := by
  apply prime_of_checked 1227491 6 [2,5,11,11159] (by decide +kernel)
  · exact @power_one 1227491 6 (1227491-1) [false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1227491)^((1227491-1)/2) ≠ 1 :=
      @power_ne_one 1227491 6 ((1227491-1)/2) [true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1227491)^((1227491-1)/5) ≠ 1 :=
      @power_ne_one 1227491 6 ((1227491-1)/5) [false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 1227491)^((1227491-1)/11) ≠ 1 :=
      @power_ne_one 1227491 6 ((1227491-1)/11) [false,true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11159 : (6 : ZMod 1227491)^((1227491-1)/11159) ≠ 1 :=
      @power_ne_one 1227491 6 ((1227491-1)/11159) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime11159,h11159,True.intro⟩

theorem prime1312559 : Nat.Prime 1312559 := by
  apply prime_of_checked 1312559 17 [2,13,19,2657] (by decide +kernel)
  · exact @power_one 1312559 17 (1312559-1) [false,true,true,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 1312559)^((1312559-1)/2) ≠ 1 :=
      @power_ne_one 1312559 17 ((1312559-1)/2) [true,true,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 1312559)^((1312559-1)/13) ≠ 1 :=
      @power_ne_one 1312559 17 ((1312559-1)/13) [false,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 1312559)^((1312559-1)/19) ≠ 1 :=
      @power_ne_one 1312559 17 ((1312559-1)/19) [false,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2657 : (17 : ZMod 1312559)^((1312559-1)/2657) ≠ 1 :=
      @power_ne_one 1312559 17 ((1312559-1)/2657) [false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime19,h19,prime2657,h2657,True.intro⟩

theorem prime1396529 : Nat.Prime 1396529 := by
  apply prime_of_checked 1396529 6 [2,2,2,2,7,37,337] (by decide +kernel)
  · exact @power_one 1396529 6 (1396529-1) [false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1396529)^((1396529-1)/2) ≠ 1 :=
      @power_ne_one 1396529 6 ((1396529-1)/2) [false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1396529)^((1396529-1)/7) ≠ 1 :=
      @power_ne_one 1396529 6 ((1396529-1)/7) [false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 1396529)^((1396529-1)/37) ≠ 1 :=
      @power_ne_one 1396529 6 ((1396529-1)/37) [false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (6 : ZMod 1396529)^((1396529-1)/337) ≠ 1 :=
      @power_ne_one 1396529 6 ((1396529-1)/337) [false,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime37,h37,prime337,h337,True.intro⟩

theorem prime1534451 : Nat.Prime 1534451 := by
  apply prime_of_checked 1534451 7 [2,5,5,30689] (by decide +kernel)
  · exact @power_one 1534451 7 (1534451-1) [false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1534451)^((1534451-1)/2) ≠ 1 :=
      @power_ne_one 1534451 7 ((1534451-1)/2) [true,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1534451)^((1534451-1)/5) ≠ 1 :=
      @power_ne_one 1534451 7 ((1534451-1)/5) [false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h30689 : (7 : ZMod 1534451)^((1534451-1)/30689) ≠ 1 :=
      @power_ne_one 1534451 7 ((1534451-1)/30689) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime30689,h30689,True.intro⟩

theorem prime1708979 : Nat.Prime 1708979 := by
  apply prime_of_checked 1708979 2 [2,89,9601] (by decide +kernel)
  · exact @power_one 1708979 2 (1708979-1) [false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1708979)^((1708979-1)/2) ≠ 1 :=
      @power_ne_one 1708979 2 ((1708979-1)/2) [true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 1708979)^((1708979-1)/89) ≠ 1 :=
      @power_ne_one 1708979 2 ((1708979-1)/89) [false,true,false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9601 : (2 : ZMod 1708979)^((1708979-1)/9601) ≠ 1 :=
      @power_ne_one 1708979 2 ((1708979-1)/9601) [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime89,h89,prime9601,h9601,True.intro⟩

theorem prime1750081 : Nat.Prime 1750081 := by
  apply prime_of_checked 1750081 13 [2,2,2,2,2,2,3,5,1823] (by decide +kernel)
  · exact @power_one 1750081 13 (1750081-1) [false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1750081)^((1750081-1)/2) ≠ 1 :=
      @power_ne_one 1750081 13 ((1750081-1)/2) [false,false,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 1750081)^((1750081-1)/3) ≠ 1 :=
      @power_ne_one 1750081 13 ((1750081-1)/3) [false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 1750081)^((1750081-1)/5) ≠ 1 :=
      @power_ne_one 1750081 13 ((1750081-1)/5) [false,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1823 : (13 : ZMod 1750081)^((1750081-1)/1823) ≠ 1 :=
      @power_ne_one 1750081 13 ((1750081-1)/1823) [false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime1823,h1823,True.intro⟩

theorem prime2017073 : Nat.Prime 2017073 := by
  apply prime_of_checked 2017073 3 [2,2,2,2,126067] (by decide +kernel)
  · exact @power_one 2017073 3 (2017073-1) [false,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2017073)^((2017073-1)/2) ≠ 1 :=
      @power_ne_one 2017073 3 ((2017073-1)/2) [false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h126067 : (3 : ZMod 2017073)^((2017073-1)/126067) ≠ 1 :=
      @power_ne_one 2017073 3 ((2017073-1)/126067) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime126067,h126067,True.intro⟩

theorem prime2057303 : Nat.Prime 2057303 := by
  apply prime_of_checked 2057303 5 [2,13,67,1181] (by decide +kernel)
  · exact @power_one 2057303 5 (2057303-1) [false,true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2057303)^((2057303-1)/2) ≠ 1 :=
      @power_ne_one 2057303 5 ((2057303-1)/2) [true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2057303)^((2057303-1)/13) ≠ 1 :=
      @power_ne_one 2057303 5 ((2057303-1)/13) [false,true,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 2057303)^((2057303-1)/67) ≠ 1 :=
      @power_ne_one 2057303 5 ((2057303-1)/67) [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1181 : (5 : ZMod 2057303)^((2057303-1)/1181) ≠ 1 :=
      @power_ne_one 2057303 5 ((2057303-1)/1181) [false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime67,h67,prime1181,h1181,True.intro⟩

theorem prime2304271 : Nat.Prime 2304271 := by
  apply prime_of_checked 2304271 3 [2,3,3,5,25603] (by decide +kernel)
  · exact @power_one 2304271 3 (2304271-1) [false,true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2304271)^((2304271-1)/2) ≠ 1 :=
      @power_ne_one 2304271 3 ((2304271-1)/2) [true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2304271)^((2304271-1)/3) ≠ 1 :=
      @power_ne_one 2304271 3 ((2304271-1)/3) [false,true,false,true,true,false,true,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2304271)^((2304271-1)/5) ≠ 1 :=
      @power_ne_one 2304271 3 ((2304271-1)/5) [false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h25603 : (3 : ZMod 2304271)^((2304271-1)/25603) ≠ 1 :=
      @power_ne_one 2304271 3 ((2304271-1)/25603) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime25603,h25603,True.intro⟩

theorem prime2731819 : Nat.Prime 2731819 := by
  apply prime_of_checked 2731819 14 [2,3,59,7717] (by decide +kernel)
  · exact @power_one 2731819 14 (2731819-1) [false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 2731819)^((2731819-1)/2) ≠ 1 :=
      @power_ne_one 2731819 14 ((2731819-1)/2) [true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 2731819)^((2731819-1)/3) ≠ 1 :=
      @power_ne_one 2731819 14 ((2731819-1)/3) [false,true,true,true,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (14 : ZMod 2731819)^((2731819-1)/59) ≠ 1 :=
      @power_ne_one 2731819 14 ((2731819-1)/59) [false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7717 : (14 : ZMod 2731819)^((2731819-1)/7717) ≠ 1 :=
      @power_ne_one 2731819 14 ((2731819-1)/7717) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime59,h59,prime7717,h7717,True.intro⟩

theorem prime3079207 : Nat.Prime 3079207 := by
  apply prime_of_checked 3079207 3 [2,3,3,13,13159] (by decide +kernel)
  · exact @power_one 3079207 3 (3079207-1) [false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3079207)^((3079207-1)/2) ≠ 1 :=
      @power_ne_one 3079207 3 ((3079207-1)/2) [true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3079207)^((3079207-1)/3) ≠ 1 :=
      @power_ne_one 3079207 3 ((3079207-1)/3) [false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 3079207)^((3079207-1)/13) ≠ 1 :=
      @power_ne_one 3079207 3 ((3079207-1)/13) [false,true,true,true,true,true,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13159 : (3 : ZMod 3079207)^((3079207-1)/13159) ≠ 1 :=
      @power_ne_one 3079207 3 ((3079207-1)/13159) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime13159,h13159,True.intro⟩

theorem prime3462233 : Nat.Prime 3462233 := by
  apply prime_of_checked 3462233 3 [2,2,2,457,947] (by decide +kernel)
  · exact @power_one 3462233 3 (3462233-1) [false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3462233)^((3462233-1)/2) ≠ 1 :=
      @power_ne_one 3462233 3 ((3462233-1)/2) [false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h457 : (3 : ZMod 3462233)^((3462233-1)/457) ≠ 1 :=
      @power_ne_one 3462233 3 ((3462233-1)/457) [false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h947 : (3 : ZMod 3462233)^((3462233-1)/947) ≠ 1 :=
      @power_ne_one 3462233 3 ((3462233-1)/947) [false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime457,h457,prime947,h947,True.intro⟩

theorem prime3526949 : Nat.Prime 3526949 := by
  apply prime_of_checked 3526949 2 [2,2,397,2221] (by decide +kernel)
  · exact @power_one 3526949 2 (3526949-1) [false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3526949)^((3526949-1)/2) ≠ 1 :=
      @power_ne_one 3526949 2 ((3526949-1)/2) [false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (2 : ZMod 3526949)^((3526949-1)/397) ≠ 1 :=
      @power_ne_one 3526949 2 ((3526949-1)/397) [false,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2221 : (2 : ZMod 3526949)^((3526949-1)/2221) ≠ 1 :=
      @power_ne_one 3526949 2 ((3526949-1)/2221) [false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime397,h397,prime2221,h2221,True.intro⟩

theorem prime3769229 : Nat.Prime 3769229 := by
  apply prime_of_checked 3769229 2 [2,2,31,113,269] (by decide +kernel)
  · exact @power_one 3769229 2 (3769229-1) [false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3769229)^((3769229-1)/2) ≠ 1 :=
      @power_ne_one 3769229 2 ((3769229-1)/2) [false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 3769229)^((3769229-1)/31) ≠ 1 :=
      @power_ne_one 3769229 2 ((3769229-1)/31) [false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 3769229)^((3769229-1)/113) ≠ 1 :=
      @power_ne_one 3769229 2 ((3769229-1)/113) [false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (2 : ZMod 3769229)^((3769229-1)/269) ≠ 1 :=
      @power_ne_one 3769229 2 ((3769229-1)/269) [false,false,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime31,h31,prime113,h113,prime269,h269,True.intro⟩

theorem prime4006939 : Nat.Prime 4006939 := by
  apply prime_of_checked 4006939 2 [2,3,13,47,1093] (by decide +kernel)
  · exact @power_one 4006939 2 (4006939-1) [false,true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4006939)^((4006939-1)/2) ≠ 1 :=
      @power_ne_one 4006939 2 ((4006939-1)/2) [true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4006939)^((4006939-1)/3) ≠ 1 :=
      @power_ne_one 4006939 2 ((4006939-1)/3) [false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 4006939)^((4006939-1)/13) ≠ 1 :=
      @power_ne_one 4006939 2 ((4006939-1)/13) [false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 4006939)^((4006939-1)/47) ≠ 1 :=
      @power_ne_one 4006939 2 ((4006939-1)/47) [false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1093 : (2 : ZMod 4006939)^((4006939-1)/1093) ≠ 1 :=
      @power_ne_one 4006939 2 ((4006939-1)/1093) [false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime47,h47,prime1093,h1093,True.intro⟩

theorem prime4246763 : Nat.Prime 4246763 := by
  apply prime_of_checked 4246763 2 [2,13,163337] (by decide +kernel)
  · exact @power_one 4246763 2 (4246763-1) [false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4246763)^((4246763-1)/2) ≠ 1 :=
      @power_ne_one 4246763 2 ((4246763-1)/2) [true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 4246763)^((4246763-1)/13) ≠ 1 :=
      @power_ne_one 4246763 2 ((4246763-1)/13) [false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163337 : (2 : ZMod 4246763)^((4246763-1)/163337) ≠ 1 :=
      @power_ne_one 4246763 2 ((4246763-1)/163337) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime163337,h163337,True.intro⟩

theorem prime4479149 : Nat.Prime 4479149 := by
  apply prime_of_checked 4479149 2 [2,2,101,11087] (by decide +kernel)
  · exact @power_one 4479149 2 (4479149-1) [false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4479149)^((4479149-1)/2) ≠ 1 :=
      @power_ne_one 4479149 2 ((4479149-1)/2) [false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 4479149)^((4479149-1)/101) ≠ 1 :=
      @power_ne_one 4479149 2 ((4479149-1)/101) [false,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11087 : (2 : ZMod 4479149)^((4479149-1)/11087) ≠ 1 :=
      @power_ne_one 4479149 2 ((4479149-1)/11087) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime101,h101,prime11087,h11087,True.intro⟩

theorem prime4756513 : Nat.Prime 4756513 := by
  apply prime_of_checked 4756513 10 [2,2,2,2,2,3,49547] (by decide +kernel)
  · exact @power_one 4756513 10 (4756513-1) [false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 4756513)^((4756513-1)/2) ≠ 1 :=
      @power_ne_one 4756513 10 ((4756513-1)/2) [false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 4756513)^((4756513-1)/3) ≠ 1 :=
      @power_ne_one 4756513 10 ((4756513-1)/3) [false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h49547 : (10 : ZMod 4756513)^((4756513-1)/49547) ≠ 1 :=
      @power_ne_one 4756513 10 ((4756513-1)/49547) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime49547,h49547,True.intro⟩

theorem prime4879951 : Nat.Prime 4879951 := by
  apply prime_of_checked 4879951 3 [2,3,5,5,32533] (by decide +kernel)
  · exact @power_one 4879951 3 (4879951-1) [false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4879951)^((4879951-1)/2) ≠ 1 :=
      @power_ne_one 4879951 3 ((4879951-1)/2) [true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4879951)^((4879951-1)/3) ≠ 1 :=
      @power_ne_one 4879951 3 ((4879951-1)/3) [false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 4879951)^((4879951-1)/5) ≠ 1 :=
      @power_ne_one 4879951 3 ((4879951-1)/5) [false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h32533 : (3 : ZMod 4879951)^((4879951-1)/32533) ≠ 1 :=
      @power_ne_one 4879951 3 ((4879951-1)/32533) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime32533,h32533,True.intro⟩

theorem prime6671549 : Nat.Prime 6671549 := by
  apply prime_of_checked 6671549 2 [2,2,13,17,7547] (by decide +kernel)
  · exact @power_one 6671549 2 (6671549-1) [false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6671549)^((6671549-1)/2) ≠ 1 :=
      @power_ne_one 6671549 2 ((6671549-1)/2) [false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 6671549)^((6671549-1)/13) ≠ 1 :=
      @power_ne_one 6671549 2 ((6671549-1)/13) [false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 6671549)^((6671549-1)/17) ≠ 1 :=
      @power_ne_one 6671549 2 ((6671549-1)/17) [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7547 : (2 : ZMod 6671549)^((6671549-1)/7547) ≠ 1 :=
      @power_ne_one 6671549 2 ((6671549-1)/7547) [false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime17,h17,prime7547,h7547,True.intro⟩

theorem prime6982643 : Nat.Prime 6982643 := by
  apply prime_of_checked 6982643 2 [2,97,35993] (by decide +kernel)
  · exact @power_one 6982643 2 (6982643-1) [false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6982643)^((6982643-1)/2) ≠ 1 :=
      @power_ne_one 6982643 2 ((6982643-1)/2) [true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 6982643)^((6982643-1)/97) ≠ 1 :=
      @power_ne_one 6982643 2 ((6982643-1)/97) [false,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h35993 : (2 : ZMod 6982643)^((6982643-1)/35993) ≠ 1 :=
      @power_ne_one 6982643 2 ((6982643-1)/35993) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime97,h97,prime35993,h35993,True.intro⟩

theorem prime7940927 : Nat.Prime 7940927 := by
  apply prime_of_checked 7940927 5 [2,7,567209] (by decide +kernel)
  · exact @power_one 7940927 5 (7940927-1) [false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7940927)^((7940927-1)/2) ≠ 1 :=
      @power_ne_one 7940927 5 ((7940927-1)/2) [true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 7940927)^((7940927-1)/7) ≠ 1 :=
      @power_ne_one 7940927 5 ((7940927-1)/7) [false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h567209 : (5 : ZMod 7940927)^((7940927-1)/567209) ≠ 1 :=
      @power_ne_one 7940927 5 ((7940927-1)/567209) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime567209,h567209,True.intro⟩

theorem prime8013757 : Nat.Prime 8013757 := by
  apply prime_of_checked 8013757 2 [2,2,3,37,18049] (by decide +kernel)
  · exact @power_one 8013757 2 (8013757-1) [false,false,true,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8013757)^((8013757-1)/2) ≠ 1 :=
      @power_ne_one 8013757 2 ((8013757-1)/2) [false,true,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8013757)^((8013757-1)/3) ≠ 1 :=
      @power_ne_one 8013757 2 ((8013757-1)/3) [false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 8013757)^((8013757-1)/37) ≠ 1 :=
      @power_ne_one 8013757 2 ((8013757-1)/37) [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18049 : (2 : ZMod 8013757)^((8013757-1)/18049) ≠ 1 :=
      @power_ne_one 8013757 2 ((8013757-1)/18049) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime37,h37,prime18049,h18049,True.intro⟩

theorem prime8229161 : Nat.Prime 8229161 := by
  apply prime_of_checked 8229161 3 [2,2,2,5,419,491] (by decide +kernel)
  · exact @power_one 8229161 3 (8229161-1) [false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8229161)^((8229161-1)/2) ≠ 1 :=
      @power_ne_one 8229161 3 ((8229161-1)/2) [false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8229161)^((8229161-1)/5) ≠ 1 :=
      @power_ne_one 8229161 3 ((8229161-1)/5) [false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (3 : ZMod 8229161)^((8229161-1)/419) ≠ 1 :=
      @power_ne_one 8229161 3 ((8229161-1)/419) [false,false,false,true,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (3 : ZMod 8229161)^((8229161-1)/491) ≠ 1 :=
      @power_ne_one 8229161 3 ((8229161-1)/491) [false,false,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime419,h419,prime491,h491,True.intro⟩

theorem prime10668533 : Nat.Prime 10668533 := by
  apply prime_of_checked 10668533 2 [2,2,7,381019] (by decide +kernel)
  · exact @power_one 10668533 2 (10668533-1) [false,false,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10668533)^((10668533-1)/2) ≠ 1 :=
      @power_ne_one 10668533 2 ((10668533-1)/2) [false,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 10668533)^((10668533-1)/7) ≠ 1 :=
      @power_ne_one 10668533 2 ((10668533-1)/7) [false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h381019 : (2 : ZMod 10668533)^((10668533-1)/381019) ≠ 1 :=
      @power_ne_one 10668533 2 ((10668533-1)/381019) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime381019,h381019,True.intro⟩

theorem prime11449657 : Nat.Prime 11449657 := by
  apply prime_of_checked 11449657 5 [2,2,2,3,3,159023] (by decide +kernel)
  · exact @power_one 11449657 5 (11449657-1) [false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 11449657)^((11449657-1)/2) ≠ 1 :=
      @power_ne_one 11449657 5 ((11449657-1)/2) [false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 11449657)^((11449657-1)/3) ≠ 1 :=
      @power_ne_one 11449657 5 ((11449657-1)/3) [false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h159023 : (5 : ZMod 11449657)^((11449657-1)/159023) ≠ 1 :=
      @power_ne_one 11449657 5 ((11449657-1)/159023) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime159023,h159023,True.intro⟩

theorem prime13082077 : Nat.Prime 13082077 := by
  apply prime_of_checked 13082077 5 [2,2,3,3,7,51913] (by decide +kernel)
  · exact @power_one 13082077 5 (13082077-1) [false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13082077)^((13082077-1)/2) ≠ 1 :=
      @power_ne_one 13082077 5 ((13082077-1)/2) [false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13082077)^((13082077-1)/3) ≠ 1 :=
      @power_ne_one 13082077 5 ((13082077-1)/3) [false,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 13082077)^((13082077-1)/7) ≠ 1 :=
      @power_ne_one 13082077 5 ((13082077-1)/7) [false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h51913 : (5 : ZMod 13082077)^((13082077-1)/51913) ≠ 1 :=
      @power_ne_one 13082077 5 ((13082077-1)/51913) [false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime51913,h51913,True.intro⟩

theorem prime13643711 : Nat.Prime 13643711 := by
  apply prime_of_checked 13643711 11 [2,5,19,71809] (by decide +kernel)
  · exact @power_one 13643711 11 (13643711-1) [false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 13643711)^((13643711-1)/2) ≠ 1 :=
      @power_ne_one 13643711 11 ((13643711-1)/2) [true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 13643711)^((13643711-1)/5) ≠ 1 :=
      @power_ne_one 13643711 11 ((13643711-1)/5) [false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 13643711)^((13643711-1)/19) ≠ 1 :=
      @power_ne_one 13643711 11 ((13643711-1)/19) [false,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71809 : (11 : ZMod 13643711)^((13643711-1)/71809) ≠ 1 :=
      @power_ne_one 13643711 11 ((13643711-1)/71809) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime19,h19,prime71809,h71809,True.intro⟩

end A154258.ThreePrime91079
