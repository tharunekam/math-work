import Mathlib
import ThreePrime428339C6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime322583 : Nat.Prime 322583 := by
  apply prime_of_checked 322583 5 [2,13,19,653] (by decide +kernel)
  · exact @power_one 322583 5 (322583-1) [false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 322583)^((322583-1)/2) ≠ 1 :=
      @power_ne_one 322583 5 ((322583-1)/2) [true,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 322583)^((322583-1)/13) ≠ 1 :=
      @power_ne_one 322583 5 ((322583-1)/13) [false,true,true,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 322583)^((322583-1)/19) ≠ 1 :=
      @power_ne_one 322583 5 ((322583-1)/19) [false,true,false,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h653 : (5 : ZMod 322583)^((322583-1)/653) ≠ 1 :=
      @power_ne_one 322583 5 ((322583-1)/653) [false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime19,h19,prime653,h653,True.intro⟩

theorem prime324469 : Nat.Prime 324469 := by
  apply prime_of_checked 324469 2 [2,2,3,3,9013] (by decide +kernel)
  · exact @power_one 324469 2 (324469-1) [false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 324469)^((324469-1)/2) ≠ 1 :=
      @power_ne_one 324469 2 ((324469-1)/2) [false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 324469)^((324469-1)/3) ≠ 1 :=
      @power_ne_one 324469 2 ((324469-1)/3) [false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9013 : (2 : ZMod 324469)^((324469-1)/9013) ≠ 1 :=
      @power_ne_one 324469 2 ((324469-1)/9013) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime9013,h9013,True.intro⟩

theorem prime339557 : Nat.Prime 339557 := by
  apply prime_of_checked 339557 2 [2,2,7,67,181] (by decide +kernel)
  · exact @power_one 339557 2 (339557-1) [false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 339557)^((339557-1)/2) ≠ 1 :=
      @power_ne_one 339557 2 ((339557-1)/2) [false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 339557)^((339557-1)/7) ≠ 1 :=
      @power_ne_one 339557 2 ((339557-1)/7) [false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 339557)^((339557-1)/67) ≠ 1 :=
      @power_ne_one 339557 2 ((339557-1)/67) [false,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 339557)^((339557-1)/181) ≠ 1 :=
      @power_ne_one 339557 2 ((339557-1)/181) [false,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime67,h67,prime181,h181,True.intro⟩

theorem prime404671 : Nat.Prime 404671 := by
  apply prime_of_checked 404671 7 [2,3,5,7,41,47] (by decide +kernel)
  · exact @power_one 404671 7 (404671-1) [false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 404671)^((404671-1)/2) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/2) [true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 404671)^((404671-1)/3) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/3) [false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 404671)^((404671-1)/5) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/5) [false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 404671)^((404671-1)/7) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/7) [false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (7 : ZMod 404671)^((404671-1)/41) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/41) [false,true,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (7 : ZMod 404671)^((404671-1)/47) ≠ 1 :=
      @power_ne_one 404671 7 ((404671-1)/47) [false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime41,h41,prime47,h47,True.intro⟩

theorem prime418709 : Nat.Prime 418709 := by
  apply prime_of_checked 418709 2 [2,2,104677] (by decide +kernel)
  · exact @power_one 418709 2 (418709-1) [false,false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 418709)^((418709-1)/2) ≠ 1 :=
      @power_ne_one 418709 2 ((418709-1)/2) [false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h104677 : (2 : ZMod 418709)^((418709-1)/104677) ≠ 1 :=
      @power_ne_one 418709 2 ((418709-1)/104677) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime104677,h104677,True.intro⟩

theorem prime423869 : Nat.Prime 423869 := by
  apply prime_of_checked 423869 2 [2,2,105967] (by decide +kernel)
  · exact @power_one 423869 2 (423869-1) [false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 423869)^((423869-1)/2) ≠ 1 :=
      @power_ne_one 423869 2 ((423869-1)/2) [false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h105967 : (2 : ZMod 423869)^((423869-1)/105967) ≠ 1 :=
      @power_ne_one 423869 2 ((423869-1)/105967) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime105967,h105967,True.intro⟩

theorem prime427309 : Nat.Prime 427309 := by
  apply prime_of_checked 427309 2 [2,2,3,7,5087] (by decide +kernel)
  · exact @power_one 427309 2 (427309-1) [false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 427309)^((427309-1)/2) ≠ 1 :=
      @power_ne_one 427309 2 ((427309-1)/2) [false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 427309)^((427309-1)/3) ≠ 1 :=
      @power_ne_one 427309 2 ((427309-1)/3) [false,false,true,false,false,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 427309)^((427309-1)/7) ≠ 1 :=
      @power_ne_one 427309 2 ((427309-1)/7) [false,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5087 : (2 : ZMod 427309)^((427309-1)/5087) ≠ 1 :=
      @power_ne_one 427309 2 ((427309-1)/5087) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime5087,h5087,True.intro⟩

theorem prime428339 : Nat.Prime 428339 := by
  apply prime_of_checked 428339 2 [2,79,2711] (by decide +kernel)
  · exact @power_one 428339 2 (428339-1) [false,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 428339)^((428339-1)/2) ≠ 1 :=
      @power_ne_one 428339 2 ((428339-1)/2) [true,false,false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 428339)^((428339-1)/79) ≠ 1 :=
      @power_ne_one 428339 2 ((428339-1)/79) [false,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2711 : (2 : ZMod 428339)^((428339-1)/2711) ≠ 1 :=
      @power_ne_one 428339 2 ((428339-1)/2711) [false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime79,h79,prime2711,h2711,True.intro⟩

theorem prime607583 : Nat.Prime 607583 := by
  apply prime_of_checked 607583 5 [2,19,59,271] (by decide +kernel)
  · exact @power_one 607583 5 (607583-1) [false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 607583)^((607583-1)/2) ≠ 1 :=
      @power_ne_one 607583 5 ((607583-1)/2) [true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 607583)^((607583-1)/19) ≠ 1 :=
      @power_ne_one 607583 5 ((607583-1)/19) [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (5 : ZMod 607583)^((607583-1)/59) ≠ 1 :=
      @power_ne_one 607583 5 ((607583-1)/59) [false,true,false,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (5 : ZMod 607583)^((607583-1)/271) ≠ 1 :=
      @power_ne_one 607583 5 ((607583-1)/271) [false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime59,h59,prime271,h271,True.intro⟩

theorem prime636409 : Nat.Prime 636409 := by
  apply prime_of_checked 636409 17 [2,2,2,3,3,8839] (by decide +kernel)
  · exact @power_one 636409 17 (636409-1) [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 636409)^((636409-1)/2) ≠ 1 :=
      @power_ne_one 636409 17 ((636409-1)/2) [false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 636409)^((636409-1)/3) ≠ 1 :=
      @power_ne_one 636409 17 ((636409-1)/3) [false,false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8839 : (17 : ZMod 636409)^((636409-1)/8839) ≠ 1 :=
      @power_ne_one 636409 17 ((636409-1)/8839) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime8839,h8839,True.intro⟩

theorem prime648097 : Nat.Prime 648097 := by
  apply prime_of_checked 648097 5 [2,2,2,2,2,3,43,157] (by decide +kernel)
  · exact @power_one 648097 5 (648097-1) [false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 648097)^((648097-1)/2) ≠ 1 :=
      @power_ne_one 648097 5 ((648097-1)/2) [false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 648097)^((648097-1)/3) ≠ 1 :=
      @power_ne_one 648097 5 ((648097-1)/3) [false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 648097)^((648097-1)/43) ≠ 1 :=
      @power_ne_one 648097 5 ((648097-1)/43) [false,false,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (5 : ZMod 648097)^((648097-1)/157) ≠ 1 :=
      @power_ne_one 648097 5 ((648097-1)/157) [false,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime157,h157,True.intro⟩

theorem prime654991 : Nat.Prime 654991 := by
  apply prime_of_checked 654991 3 [2,3,5,7,3119] (by decide +kernel)
  · exact @power_one 654991 3 (654991-1) [false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 654991)^((654991-1)/2) ≠ 1 :=
      @power_ne_one 654991 3 ((654991-1)/2) [true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 654991)^((654991-1)/3) ≠ 1 :=
      @power_ne_one 654991 3 ((654991-1)/3) [false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 654991)^((654991-1)/5) ≠ 1 :=
      @power_ne_one 654991 3 ((654991-1)/5) [false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 654991)^((654991-1)/7) ≠ 1 :=
      @power_ne_one 654991 3 ((654991-1)/7) [false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3119 : (3 : ZMod 654991)^((654991-1)/3119) ≠ 1 :=
      @power_ne_one 654991 3 ((654991-1)/3119) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime3119,h3119,True.intro⟩

theorem prime823703 : Nat.Prime 823703 := by
  apply prime_of_checked 823703 5 [2,11,37441] (by decide +kernel)
  · exact @power_one 823703 5 (823703-1) [false,true,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 823703)^((823703-1)/2) ≠ 1 :=
      @power_ne_one 823703 5 ((823703-1)/2) [true,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 823703)^((823703-1)/11) ≠ 1 :=
      @power_ne_one 823703 5 ((823703-1)/11) [false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37441 : (5 : ZMod 823703)^((823703-1)/37441) ≠ 1 :=
      @power_ne_one 823703 5 ((823703-1)/37441) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime37441,h37441,True.intro⟩

theorem prime951109 : Nat.Prime 951109 := by
  apply prime_of_checked 951109 7 [2,2,3,79259] (by decide +kernel)
  · exact @power_one 951109 7 (951109-1) [false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 951109)^((951109-1)/2) ≠ 1 :=
      @power_ne_one 951109 7 ((951109-1)/2) [false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 951109)^((951109-1)/3) ≠ 1 :=
      @power_ne_one 951109 7 ((951109-1)/3) [false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79259 : (7 : ZMod 951109)^((951109-1)/79259) ≠ 1 :=
      @power_ne_one 951109 7 ((951109-1)/79259) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime79259,h79259,True.intro⟩

theorem prime961313 : Nat.Prime 961313 := by
  apply prime_of_checked 961313 3 [2,2,2,2,2,11,2731] (by decide +kernel)
  · exact @power_one 961313 3 (961313-1) [false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 961313)^((961313-1)/2) ≠ 1 :=
      @power_ne_one 961313 3 ((961313-1)/2) [false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 961313)^((961313-1)/11) ≠ 1 :=
      @power_ne_one 961313 3 ((961313-1)/11) [false,false,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2731 : (3 : ZMod 961313)^((961313-1)/2731) ≠ 1 :=
      @power_ne_one 961313 3 ((961313-1)/2731) [false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime2731,h2731,True.intro⟩

theorem prime981283 : Nat.Prime 981283 := by
  apply prime_of_checked 981283 2 [2,3,67,2441] (by decide +kernel)
  · exact @power_one 981283 2 (981283-1) [false,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 981283)^((981283-1)/2) ≠ 1 :=
      @power_ne_one 981283 2 ((981283-1)/2) [true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 981283)^((981283-1)/3) ≠ 1 :=
      @power_ne_one 981283 2 ((981283-1)/3) [false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 981283)^((981283-1)/67) ≠ 1 :=
      @power_ne_one 981283 2 ((981283-1)/67) [false,true,true,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2441 : (2 : ZMod 981283)^((981283-1)/2441) ≠ 1 :=
      @power_ne_one 981283 2 ((981283-1)/2441) [false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime67,h67,prime2441,h2441,True.intro⟩

theorem prime987433 : Nat.Prime 987433 := by
  apply prime_of_checked 987433 5 [2,2,2,3,41143] (by decide +kernel)
  · exact @power_one 987433 5 (987433-1) [false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 987433)^((987433-1)/2) ≠ 1 :=
      @power_ne_one 987433 5 ((987433-1)/2) [false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 987433)^((987433-1)/3) ≠ 1 :=
      @power_ne_one 987433 5 ((987433-1)/3) [false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41143 : (5 : ZMod 987433)^((987433-1)/41143) ≠ 1 :=
      @power_ne_one 987433 5 ((987433-1)/41143) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime41143,h41143,True.intro⟩

theorem prime1052731 : Nat.Prime 1052731 := by
  apply prime_of_checked 1052731 3 [2,3,3,3,5,7,557] (by decide +kernel)
  · exact @power_one 1052731 3 (1052731-1) [false,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1052731)^((1052731-1)/2) ≠ 1 :=
      @power_ne_one 1052731 3 ((1052731-1)/2) [true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1052731)^((1052731-1)/3) ≠ 1 :=
      @power_ne_one 1052731 3 ((1052731-1)/3) [false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1052731)^((1052731-1)/5) ≠ 1 :=
      @power_ne_one 1052731 3 ((1052731-1)/5) [false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1052731)^((1052731-1)/7) ≠ 1 :=
      @power_ne_one 1052731 3 ((1052731-1)/7) [false,true,true,false,true,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (3 : ZMod 1052731)^((1052731-1)/557) ≠ 1 :=
      @power_ne_one 1052731 3 ((1052731-1)/557) [false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime557,h557,True.intro⟩

theorem prime1094441 : Nat.Prime 1094441 := by
  apply prime_of_checked 1094441 3 [2,2,2,5,27361] (by decide +kernel)
  · exact @power_one 1094441 3 (1094441-1) [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1094441)^((1094441-1)/2) ≠ 1 :=
      @power_ne_one 1094441 3 ((1094441-1)/2) [false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1094441)^((1094441-1)/5) ≠ 1 :=
      @power_ne_one 1094441 3 ((1094441-1)/5) [false,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h27361 : (3 : ZMod 1094441)^((1094441-1)/27361) ≠ 1 :=
      @power_ne_one 1094441 3 ((1094441-1)/27361) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime27361,h27361,True.intro⟩

theorem prime1198661 : Nat.Prime 1198661 := by
  apply prime_of_checked 1198661 2 [2,2,5,73,821] (by decide +kernel)
  · exact @power_one 1198661 2 (1198661-1) [false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1198661)^((1198661-1)/2) ≠ 1 :=
      @power_ne_one 1198661 2 ((1198661-1)/2) [false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1198661)^((1198661-1)/5) ≠ 1 :=
      @power_ne_one 1198661 2 ((1198661-1)/5) [false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 1198661)^((1198661-1)/73) ≠ 1 :=
      @power_ne_one 1198661 2 ((1198661-1)/73) [false,false,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h821 : (2 : ZMod 1198661)^((1198661-1)/821) ≠ 1 :=
      @power_ne_one 1198661 2 ((1198661-1)/821) [false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime73,h73,prime821,h821,True.intro⟩

theorem prime1215167 : Nat.Prime 1215167 := by
  apply prime_of_checked 1215167 5 [2,607583] (by decide +kernel)
  · exact @power_one 1215167 5 (1215167-1) [false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1215167)^((1215167-1)/2) ≠ 1 :=
      @power_ne_one 1215167 5 ((1215167-1)/2) [true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h607583 : (5 : ZMod 1215167)^((1215167-1)/607583) ≠ 1 :=
      @power_ne_one 1215167 5 ((1215167-1)/607583) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime607583,h607583,True.intro⟩

theorem prime1273507 : Nat.Prime 1273507 := by
  apply prime_of_checked 1273507 3 [2,3,13,29,563] (by decide +kernel)
  · exact @power_one 1273507 3 (1273507-1) [false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1273507)^((1273507-1)/2) ≠ 1 :=
      @power_ne_one 1273507 3 ((1273507-1)/2) [true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1273507)^((1273507-1)/3) ≠ 1 :=
      @power_ne_one 1273507 3 ((1273507-1)/3) [false,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1273507)^((1273507-1)/13) ≠ 1 :=
      @power_ne_one 1273507 3 ((1273507-1)/13) [false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1273507)^((1273507-1)/29) ≠ 1 :=
      @power_ne_one 1273507 3 ((1273507-1)/29) [false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (3 : ZMod 1273507)^((1273507-1)/563) ≠ 1 :=
      @power_ne_one 1273507 3 ((1273507-1)/563) [false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime29,h29,prime563,h563,True.intro⟩

theorem prime1363807 : Nat.Prime 1363807 := by
  apply prime_of_checked 1363807 3 [2,3,3,75767] (by decide +kernel)
  · exact @power_one 1363807 3 (1363807-1) [false,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1363807)^((1363807-1)/2) ≠ 1 :=
      @power_ne_one 1363807 3 ((1363807-1)/2) [true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1363807)^((1363807-1)/3) ≠ 1 :=
      @power_ne_one 1363807 3 ((1363807-1)/3) [false,true,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h75767 : (3 : ZMod 1363807)^((1363807-1)/75767) ≠ 1 :=
      @power_ne_one 1363807 3 ((1363807-1)/75767) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime75767,h75767,True.intro⟩

theorem prime1394321 : Nat.Prime 1394321 := by
  apply prime_of_checked 1394321 3 [2,2,2,2,5,29,601] (by decide +kernel)
  · exact @power_one 1394321 3 (1394321-1) [false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1394321)^((1394321-1)/2) ≠ 1 :=
      @power_ne_one 1394321 3 ((1394321-1)/2) [false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1394321)^((1394321-1)/5) ≠ 1 :=
      @power_ne_one 1394321 3 ((1394321-1)/5) [false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1394321)^((1394321-1)/29) ≠ 1 :=
      @power_ne_one 1394321 3 ((1394321-1)/29) [false,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h601 : (3 : ZMod 1394321)^((1394321-1)/601) ≠ 1 :=
      @power_ne_one 1394321 3 ((1394321-1)/601) [false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime29,h29,prime601,h601,True.intro⟩

theorem prime1491851 : Nat.Prime 1491851 := by
  apply prime_of_checked 1491851 2 [2,5,5,29837] (by decide +kernel)
  · exact @power_one 1491851 2 (1491851-1) [false,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1491851)^((1491851-1)/2) ≠ 1 :=
      @power_ne_one 1491851 2 ((1491851-1)/2) [true,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1491851)^((1491851-1)/5) ≠ 1 :=
      @power_ne_one 1491851 2 ((1491851-1)/5) [false,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29837 : (2 : ZMod 1491851)^((1491851-1)/29837) ≠ 1 :=
      @power_ne_one 1491851 2 ((1491851-1)/29837) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime29837,h29837,True.intro⟩

theorem prime2046853 : Nat.Prime 2046853 := by
  apply prime_of_checked 2046853 2 [2,2,3,3,56857] (by decide +kernel)
  · exact @power_one 2046853 2 (2046853-1) [false,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2046853)^((2046853-1)/2) ≠ 1 :=
      @power_ne_one 2046853 2 ((2046853-1)/2) [false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2046853)^((2046853-1)/3) ≠ 1 :=
      @power_ne_one 2046853 2 ((2046853-1)/3) [false,false,true,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h56857 : (2 : ZMod 2046853)^((2046853-1)/56857) ≠ 1 :=
      @power_ne_one 2046853 2 ((2046853-1)/56857) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime56857,h56857,True.intro⟩

theorem prime2136817 : Nat.Prime 2136817 := by
  apply prime_of_checked 2136817 13 [2,2,2,2,3,3,11,19,71] (by decide +kernel)
  · exact @power_one 2136817 13 (2136817-1) [false,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 2136817)^((2136817-1)/2) ≠ 1 :=
      @power_ne_one 2136817 13 ((2136817-1)/2) [false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2136817)^((2136817-1)/3) ≠ 1 :=
      @power_ne_one 2136817 13 ((2136817-1)/3) [false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 2136817)^((2136817-1)/11) ≠ 1 :=
      @power_ne_one 2136817 13 ((2136817-1)/11) [false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 2136817)^((2136817-1)/19) ≠ 1 :=
      @power_ne_one 2136817 13 ((2136817-1)/19) [false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (13 : ZMod 2136817)^((2136817-1)/71) ≠ 1 :=
      @power_ne_one 2136817 13 ((2136817-1)/71) [false,false,false,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime19,h19,prime71,h71,True.intro⟩

theorem prime2374147 : Nat.Prime 2374147 := by
  apply prime_of_checked 2374147 5 [2,3,3,41,3217] (by decide +kernel)
  · exact @power_one 2374147 5 (2374147-1) [false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2374147)^((2374147-1)/2) ≠ 1 :=
      @power_ne_one 2374147 5 ((2374147-1)/2) [true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2374147)^((2374147-1)/3) ≠ 1 :=
      @power_ne_one 2374147 5 ((2374147-1)/3) [false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2374147)^((2374147-1)/41) ≠ 1 :=
      @power_ne_one 2374147 5 ((2374147-1)/41) [false,true,false,false,true,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3217 : (5 : ZMod 2374147)^((2374147-1)/3217) ≠ 1 :=
      @power_ne_one 2374147 5 ((2374147-1)/3217) [false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime41,h41,prime3217,h3217,True.intro⟩

theorem prime2461457 : Nat.Prime 2461457 := by
  apply prime_of_checked 2461457 3 [2,2,2,2,153841] (by decide +kernel)
  · exact @power_one 2461457 3 (2461457-1) [false,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2461457)^((2461457-1)/2) ≠ 1 :=
      @power_ne_one 2461457 3 ((2461457-1)/2) [false,false,false,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h153841 : (3 : ZMod 2461457)^((2461457-1)/153841) ≠ 1 :=
      @power_ne_one 2461457 3 ((2461457-1)/153841) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime153841,h153841,True.intro⟩

theorem prime2661341 : Nat.Prime 2661341 := by
  apply prime_of_checked 2661341 2 [2,2,5,11,12097] (by decide +kernel)
  · exact @power_one 2661341 2 (2661341-1) [false,false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2661341)^((2661341-1)/2) ≠ 1 :=
      @power_ne_one 2661341 2 ((2661341-1)/2) [false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2661341)^((2661341-1)/5) ≠ 1 :=
      @power_ne_one 2661341 2 ((2661341-1)/5) [false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2661341)^((2661341-1)/11) ≠ 1 :=
      @power_ne_one 2661341 2 ((2661341-1)/11) [false,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12097 : (2 : ZMod 2661341)^((2661341-1)/12097) ≠ 1 :=
      @power_ne_one 2661341 2 ((2661341-1)/12097) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime12097,h12097,True.intro⟩

theorem prime3244691 : Nat.Prime 3244691 := by
  apply prime_of_checked 3244691 2 [2,5,324469] (by decide +kernel)
  · exact @power_one 3244691 2 (3244691-1) [false,true,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3244691)^((3244691-1)/2) ≠ 1 :=
      @power_ne_one 3244691 2 ((3244691-1)/2) [true,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3244691)^((3244691-1)/5) ≠ 1 :=
      @power_ne_one 3244691 2 ((3244691-1)/5) [false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h324469 : (2 : ZMod 3244691)^((3244691-1)/324469) ≠ 1 :=
      @power_ne_one 3244691 2 ((3244691-1)/324469) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime324469,h324469,True.intro⟩

theorem prime3321739 : Nat.Prime 3321739 := by
  apply prime_of_checked 3321739 2 [2,3,3,7,41,643] (by decide +kernel)
  · exact @power_one 3321739 2 (3321739-1) [false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3321739)^((3321739-1)/2) ≠ 1 :=
      @power_ne_one 3321739 2 ((3321739-1)/2) [true,false,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3321739)^((3321739-1)/3) ≠ 1 :=
      @power_ne_one 3321739 2 ((3321739-1)/3) [false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3321739)^((3321739-1)/7) ≠ 1 :=
      @power_ne_one 3321739 2 ((3321739-1)/7) [false,true,true,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 3321739)^((3321739-1)/41) ≠ 1 :=
      @power_ne_one 3321739 2 ((3321739-1)/41) [false,true,false,true,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 3321739)^((3321739-1)/643) ≠ 1 :=
      @power_ne_one 3321739 2 ((3321739-1)/643) [false,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime41,h41,prime643,h643,True.intro⟩

theorem prime3602897 : Nat.Prime 3602897 := by
  apply prime_of_checked 3602897 5 [2,2,2,2,11,11,1861] (by decide +kernel)
  · exact @power_one 3602897 5 (3602897-1) [false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3602897)^((3602897-1)/2) ≠ 1 :=
      @power_ne_one 3602897 5 ((3602897-1)/2) [false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 3602897)^((3602897-1)/11) ≠ 1 :=
      @power_ne_one 3602897 5 ((3602897-1)/11) [false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1861 : (5 : ZMod 3602897)^((3602897-1)/1861) ≠ 1 :=
      @power_ne_one 3602897 5 ((3602897-1)/1861) [false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime11,h11,prime1861,h1861,True.intro⟩

theorem prime4277953 : Nat.Prime 4277953 := by
  apply prime_of_checked 4277953 5 [2,2,2,2,2,2,3,3,7,1061] (by decide +kernel)
  · exact @power_one 4277953 5 (4277953-1) [false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4277953)^((4277953-1)/2) ≠ 1 :=
      @power_ne_one 4277953 5 ((4277953-1)/2) [false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4277953)^((4277953-1)/3) ≠ 1 :=
      @power_ne_one 4277953 5 ((4277953-1)/3) [false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 4277953)^((4277953-1)/7) ≠ 1 :=
      @power_ne_one 4277953 5 ((4277953-1)/7) [false,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1061 : (5 : ZMod 4277953)^((4277953-1)/1061) ≠ 1 :=
      @power_ne_one 4277953 5 ((4277953-1)/1061) [false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime1061,h1061,True.intro⟩

theorem prime5094029 : Nat.Prime 5094029 := by
  apply prime_of_checked 5094029 2 [2,2,1273507] (by decide +kernel)
  · exact @power_one 5094029 2 (5094029-1) [false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5094029)^((5094029-1)/2) ≠ 1 :=
      @power_ne_one 5094029 2 ((5094029-1)/2) [false,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1273507 : (2 : ZMod 5094029)^((5094029-1)/1273507) ≠ 1 :=
      @power_ne_one 5094029 2 ((5094029-1)/1273507) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1273507,h1273507,True.intro⟩

theorem prime5101471 : Nat.Prime 5101471 := by
  apply prime_of_checked 5101471 3 [2,3,3,5,11,5153] (by decide +kernel)
  · exact @power_one 5101471 3 (5101471-1) [false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5101471)^((5101471-1)/2) ≠ 1 :=
      @power_ne_one 5101471 3 ((5101471-1)/2) [true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5101471)^((5101471-1)/3) ≠ 1 :=
      @power_ne_one 5101471 3 ((5101471-1)/3) [false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 5101471)^((5101471-1)/5) ≠ 1 :=
      @power_ne_one 5101471 3 ((5101471-1)/5) [false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 5101471)^((5101471-1)/11) ≠ 1 :=
      @power_ne_one 5101471 3 ((5101471-1)/11) [false,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5153 : (3 : ZMod 5101471)^((5101471-1)/5153) ≠ 1 :=
      @power_ne_one 5101471 3 ((5101471-1)/5153) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime11,h11,prime5153,h5153,True.intro⟩

theorem prime5429251 : Nat.Prime 5429251 := by
  apply prime_of_checked 5429251 2 [2,3,3,5,5,5,19,127] (by decide +kernel)
  · exact @power_one 5429251 2 (5429251-1) [false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5429251)^((5429251-1)/2) ≠ 1 :=
      @power_ne_one 5429251 2 ((5429251-1)/2) [true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5429251)^((5429251-1)/3) ≠ 1 :=
      @power_ne_one 5429251 2 ((5429251-1)/3) [false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5429251)^((5429251-1)/5) ≠ 1 :=
      @power_ne_one 5429251 2 ((5429251-1)/5) [false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 5429251)^((5429251-1)/19) ≠ 1 :=
      @power_ne_one 5429251 2 ((5429251-1)/19) [false,true,true,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 5429251)^((5429251-1)/127) ≠ 1 :=
      @power_ne_one 5429251 2 ((5429251-1)/127) [false,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime19,h19,prime127,h127,True.intro⟩

theorem prime6132149 : Nat.Prime 6132149 := by
  apply prime_of_checked 6132149 2 [2,2,11,139367] (by decide +kernel)
  · exact @power_one 6132149 2 (6132149-1) [false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6132149)^((6132149-1)/2) ≠ 1 :=
      @power_ne_one 6132149 2 ((6132149-1)/2) [false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 6132149)^((6132149-1)/11) ≠ 1 :=
      @power_ne_one 6132149 2 ((6132149-1)/11) [false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139367 : (2 : ZMod 6132149)^((6132149-1)/139367) ≠ 1 :=
      @power_ne_one 6132149 2 ((6132149-1)/139367) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime139367,h139367,True.intro⟩

theorem prime6396997 : Nat.Prime 6396997 := by
  apply prime_of_checked 6396997 2 [2,2,3,19,28057] (by decide +kernel)
  · exact @power_one 6396997 2 (6396997-1) [false,false,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6396997)^((6396997-1)/2) ≠ 1 :=
      @power_ne_one 6396997 2 ((6396997-1)/2) [false,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6396997)^((6396997-1)/3) ≠ 1 :=
      @power_ne_one 6396997 2 ((6396997-1)/3) [false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 6396997)^((6396997-1)/19) ≠ 1 :=
      @power_ne_one 6396997 2 ((6396997-1)/19) [false,false,true,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h28057 : (2 : ZMod 6396997)^((6396997-1)/28057) ≠ 1 :=
      @power_ne_one 6396997 2 ((6396997-1)/28057) [false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime19,h19,prime28057,h28057,True.intro⟩

theorem prime7509013 : Nat.Prime 7509013 := by
  apply prime_of_checked 7509013 2 [2,2,3,7,89393] (by decide +kernel)
  · exact @power_one 7509013 2 (7509013-1) [false,false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7509013)^((7509013-1)/2) ≠ 1 :=
      @power_ne_one 7509013 2 ((7509013-1)/2) [false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7509013)^((7509013-1)/3) ≠ 1 :=
      @power_ne_one 7509013 2 ((7509013-1)/3) [false,false,true,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7509013)^((7509013-1)/7) ≠ 1 :=
      @power_ne_one 7509013 2 ((7509013-1)/7) [false,false,true,true,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89393 : (2 : ZMod 7509013)^((7509013-1)/89393) ≠ 1 :=
      @power_ne_one 7509013 2 ((7509013-1)/89393) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime89393,h89393,True.intro⟩

end A154258.ThreePrime428339
