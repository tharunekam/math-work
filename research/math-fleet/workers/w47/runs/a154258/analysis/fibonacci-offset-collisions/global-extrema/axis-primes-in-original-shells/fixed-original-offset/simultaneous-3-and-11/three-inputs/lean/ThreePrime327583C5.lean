import Mathlib
import ThreePrime327583C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime10949 : Nat.Prime 10949 := by
  apply prime_of_checked 10949 2 [2,2,7,17,23] (by decide +kernel)
  · exact @power_one 10949 2 (10949-1) [false,false,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10949)^((10949-1)/2) ≠ 1 :=
      @power_ne_one 10949 2 ((10949-1)/2) [false,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 10949)^((10949-1)/7) ≠ 1 :=
      @power_ne_one 10949 2 ((10949-1)/7) [false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 10949)^((10949-1)/17) ≠ 1 :=
      @power_ne_one 10949 2 ((10949-1)/17) [false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 10949)^((10949-1)/23) ≠ 1 :=
      @power_ne_one 10949 2 ((10949-1)/23) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime17,h17,prime23,h23,True.intro⟩

theorem prime11701 : Nat.Prime 11701 := by
  apply prime_of_checked 11701 6 [2,2,3,3,5,5,13] (by decide +kernel)
  · exact @power_one 11701 6 (11701-1) [false,false,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 11701)^((11701-1)/2) ≠ 1 :=
      @power_ne_one 11701 6 ((11701-1)/2) [false,true,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 11701)^((11701-1)/3) ≠ 1 :=
      @power_ne_one 11701 6 ((11701-1)/3) [false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 11701)^((11701-1)/5) ≠ 1 :=
      @power_ne_one 11701 6 ((11701-1)/5) [false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 11701)^((11701-1)/13) ≠ 1 :=
      @power_ne_one 11701 6 ((11701-1)/13) [false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime13,h13,True.intro⟩

theorem prime12437 : Nat.Prime 12437 := by
  apply prime_of_checked 12437 2 [2,2,3109] (by decide +kernel)
  · exact @power_one 12437 2 (12437-1) [false,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12437)^((12437-1)/2) ≠ 1 :=
      @power_ne_one 12437 2 ((12437-1)/2) [false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3109 : (2 : ZMod 12437)^((12437-1)/3109) ≠ 1 :=
      @power_ne_one 12437 2 ((12437-1)/3109) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3109,h3109,True.intro⟩

theorem prime13877 : Nat.Prime 13877 := by
  apply prime_of_checked 13877 2 [2,2,3469] (by decide +kernel)
  · exact @power_one 13877 2 (13877-1) [false,false,true,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13877)^((13877-1)/2) ≠ 1 :=
      @power_ne_one 13877 2 ((13877-1)/2) [false,true,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3469 : (2 : ZMod 13877)^((13877-1)/3469) ≠ 1 :=
      @power_ne_one 13877 2 ((13877-1)/3469) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3469,h3469,True.intro⟩

theorem prime14923 : Nat.Prime 14923 := by
  apply prime_of_checked 14923 2 [2,3,3,829] (by decide +kernel)
  · exact @power_one 14923 2 (14923-1) [false,true,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14923)^((14923-1)/2) ≠ 1 :=
      @power_ne_one 14923 2 ((14923-1)/2) [true,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14923)^((14923-1)/3) ≠ 1 :=
      @power_ne_one 14923 2 ((14923-1)/3) [false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h829 : (2 : ZMod 14923)^((14923-1)/829) ≠ 1 :=
      @power_ne_one 14923 2 ((14923-1)/829) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime829,h829,True.intro⟩

theorem prime15259 : Nat.Prime 15259 := by
  apply prime_of_checked 15259 2 [2,3,2543] (by decide +kernel)
  · exact @power_one 15259 2 (15259-1) [false,true,false,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15259)^((15259-1)/2) ≠ 1 :=
      @power_ne_one 15259 2 ((15259-1)/2) [true,false,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15259)^((15259-1)/3) ≠ 1 :=
      @power_ne_one 15259 2 ((15259-1)/3) [false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2543 : (2 : ZMod 15259)^((15259-1)/2543) ≠ 1 :=
      @power_ne_one 15259 2 ((15259-1)/2543) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime2543,h2543,True.intro⟩

theorem prime16651 : Nat.Prime 16651 := by
  apply prime_of_checked 16651 2 [2,3,3,5,5,37] (by decide +kernel)
  · exact @power_one 16651 2 (16651-1) [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 16651)^((16651-1)/2) ≠ 1 :=
      @power_ne_one 16651 2 ((16651-1)/2) [true,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 16651)^((16651-1)/3) ≠ 1 :=
      @power_ne_one 16651 2 ((16651-1)/3) [false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 16651)^((16651-1)/5) ≠ 1 :=
      @power_ne_one 16651 2 ((16651-1)/5) [false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 16651)^((16651-1)/37) ≠ 1 :=
      @power_ne_one 16651 2 ((16651-1)/37) [false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime37,h37,True.intro⟩

theorem prime18131 : Nat.Prime 18131 := by
  apply prime_of_checked 18131 7 [2,5,7,7,37] (by decide +kernel)
  · exact @power_one 18131 7 (18131-1) [false,true,false,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 18131)^((18131-1)/2) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/2) [true,false,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 18131)^((18131-1)/5) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/5) [false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 18131)^((18131-1)/7) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/7) [false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 18131)^((18131-1)/37) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/37) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime7,h7,prime37,h37,True.intro⟩

theorem prime18199 : Nat.Prime 18199 := by
  apply prime_of_checked 18199 11 [2,3,3,3,337] (by decide +kernel)
  · exact @power_one 18199 11 (18199-1) [false,true,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 18199)^((18199-1)/2) ≠ 1 :=
      @power_ne_one 18199 11 ((18199-1)/2) [true,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 18199)^((18199-1)/3) ≠ 1 :=
      @power_ne_one 18199 11 ((18199-1)/3) [false,true,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (11 : ZMod 18199)^((18199-1)/337) ≠ 1 :=
      @power_ne_one 18199 11 ((18199-1)/337) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime337,h337,True.intro⟩

theorem prime19891 : Nat.Prime 19891 := by
  apply prime_of_checked 19891 2 [2,3,3,5,13,17] (by decide +kernel)
  · exact @power_one 19891 2 (19891-1) [false,true,false,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19891)^((19891-1)/2) ≠ 1 :=
      @power_ne_one 19891 2 ((19891-1)/2) [true,false,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 19891)^((19891-1)/3) ≠ 1 :=
      @power_ne_one 19891 2 ((19891-1)/3) [false,true,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 19891)^((19891-1)/5) ≠ 1 :=
      @power_ne_one 19891 2 ((19891-1)/5) [false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 19891)^((19891-1)/13) ≠ 1 :=
      @power_ne_one 19891 2 ((19891-1)/13) [false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 19891)^((19891-1)/17) ≠ 1 :=
      @power_ne_one 19891 2 ((19891-1)/17) [false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime13,h13,prime17,h17,True.intro⟩

theorem prime20147 : Nat.Prime 20147 := by
  apply prime_of_checked 20147 6 [2,7,1439] (by decide +kernel)
  · exact @power_one 20147 6 (20147-1) [false,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 20147)^((20147-1)/2) ≠ 1 :=
      @power_ne_one 20147 6 ((20147-1)/2) [true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 20147)^((20147-1)/7) ≠ 1 :=
      @power_ne_one 20147 6 ((20147-1)/7) [false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1439 : (6 : ZMod 20147)^((20147-1)/1439) ≠ 1 :=
      @power_ne_one 20147 6 ((20147-1)/1439) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime1439,h1439,True.intro⟩

theorem prime20407 : Nat.Prime 20407 := by
  apply prime_of_checked 20407 5 [2,3,19,179] (by decide +kernel)
  · exact @power_one 20407 5 (20407-1) [false,true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 20407)^((20407-1)/2) ≠ 1 :=
      @power_ne_one 20407 5 ((20407-1)/2) [true,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 20407)^((20407-1)/3) ≠ 1 :=
      @power_ne_one 20407 5 ((20407-1)/3) [false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 20407)^((20407-1)/19) ≠ 1 :=
      @power_ne_one 20407 5 ((20407-1)/19) [false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (5 : ZMod 20407)^((20407-1)/179) ≠ 1 :=
      @power_ne_one 20407 5 ((20407-1)/179) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime179,h179,True.intro⟩

theorem prime21221 : Nat.Prime 21221 := by
  apply prime_of_checked 21221 2 [2,2,5,1061] (by decide +kernel)
  · exact @power_one 21221 2 (21221-1) [false,false,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21221)^((21221-1)/2) ≠ 1 :=
      @power_ne_one 21221 2 ((21221-1)/2) [false,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 21221)^((21221-1)/5) ≠ 1 :=
      @power_ne_one 21221 2 ((21221-1)/5) [false,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1061 : (2 : ZMod 21221)^((21221-1)/1061) ≠ 1 :=
      @power_ne_one 21221 2 ((21221-1)/1061) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime1061,h1061,True.intro⟩

theorem prime22639 : Nat.Prime 22639 := by
  apply prime_of_checked 22639 6 [2,3,7,7,7,11] (by decide +kernel)
  · exact @power_one 22639 6 (22639-1) [false,true,true,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 22639)^((22639-1)/2) ≠ 1 :=
      @power_ne_one 22639 6 ((22639-1)/2) [true,true,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 22639)^((22639-1)/3) ≠ 1 :=
      @power_ne_one 22639 6 ((22639-1)/3) [false,true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 22639)^((22639-1)/7) ≠ 1 :=
      @power_ne_one 22639 6 ((22639-1)/7) [false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 22639)^((22639-1)/11) ≠ 1 :=
      @power_ne_one 22639 6 ((22639-1)/11) [false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime7,h7,prime11,h11,True.intro⟩

theorem prime22853 : Nat.Prime 22853 := by
  apply prime_of_checked 22853 2 [2,2,29,197] (by decide +kernel)
  · exact @power_one 22853 2 (22853-1) [false,false,true,false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22853)^((22853-1)/2) ≠ 1 :=
      @power_ne_one 22853 2 ((22853-1)/2) [false,true,false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 22853)^((22853-1)/29) ≠ 1 :=
      @power_ne_one 22853 2 ((22853-1)/29) [false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 22853)^((22853-1)/197) ≠ 1 :=
      @power_ne_one 22853 2 ((22853-1)/197) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime29,h29,prime197,h197,True.intro⟩

theorem prime24113 : Nat.Prime 24113 := by
  apply prime_of_checked 24113 3 [2,2,2,2,11,137] (by decide +kernel)
  · exact @power_one 24113 3 (24113-1) [false,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 24113)^((24113-1)/2) ≠ 1 :=
      @power_ne_one 24113 3 ((24113-1)/2) [false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 24113)^((24113-1)/11) ≠ 1 :=
      @power_ne_one 24113 3 ((24113-1)/11) [false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 24113)^((24113-1)/137) ≠ 1 :=
      @power_ne_one 24113 3 ((24113-1)/137) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime137,h137,True.intro⟩

theorem prime26189 : Nat.Prime 26189 := by
  apply prime_of_checked 26189 2 [2,2,6547] (by decide +kernel)
  · exact @power_one 26189 2 (26189-1) [false,false,true,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 26189)^((26189-1)/2) ≠ 1 :=
      @power_ne_one 26189 2 ((26189-1)/2) [false,true,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6547 : (2 : ZMod 26189)^((26189-1)/6547) ≠ 1 :=
      @power_ne_one 26189 2 ((26189-1)/6547) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime6547,h6547,True.intro⟩

theorem prime26981 : Nat.Prime 26981 := by
  apply prime_of_checked 26981 3 [2,2,5,19,71] (by decide +kernel)
  · exact @power_one 26981 3 (26981-1) [false,false,true,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 26981)^((26981-1)/2) ≠ 1 :=
      @power_ne_one 26981 3 ((26981-1)/2) [false,true,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 26981)^((26981-1)/5) ≠ 1 :=
      @power_ne_one 26981 3 ((26981-1)/5) [false,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 26981)^((26981-1)/19) ≠ 1 :=
      @power_ne_one 26981 3 ((26981-1)/19) [false,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 26981)^((26981-1)/71) ≠ 1 :=
      @power_ne_one 26981 3 ((26981-1)/71) [false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime19,h19,prime71,h71,True.intro⟩

theorem prime28571 : Nat.Prime 28571 := by
  apply prime_of_checked 28571 2 [2,5,2857] (by decide +kernel)
  · exact @power_one 28571 2 (28571-1) [false,true,false,true,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 28571)^((28571-1)/2) ≠ 1 :=
      @power_ne_one 28571 2 ((28571-1)/2) [true,false,true,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 28571)^((28571-1)/5) ≠ 1 :=
      @power_ne_one 28571 2 ((28571-1)/5) [false,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2857 : (2 : ZMod 28571)^((28571-1)/2857) ≠ 1 :=
      @power_ne_one 28571 2 ((28571-1)/2857) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime2857,h2857,True.intro⟩

theorem prime28751 : Nat.Prime 28751 := by
  apply prime_of_checked 28751 14 [2,5,5,5,5,23] (by decide +kernel)
  · exact @power_one 28751 14 (28751-1) [false,true,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 28751)^((28751-1)/2) ≠ 1 :=
      @power_ne_one 28751 14 ((28751-1)/2) [true,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 28751)^((28751-1)/5) ≠ 1 :=
      @power_ne_one 28751 14 ((28751-1)/5) [false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (14 : ZMod 28751)^((28751-1)/23) ≠ 1 :=
      @power_ne_one 28751 14 ((28751-1)/23) [false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime5,h5,prime23,h23,True.intro⟩

theorem prime29761 : Nat.Prime 29761 := by
  apply prime_of_checked 29761 17 [2,2,2,2,2,2,3,5,31] (by decide +kernel)
  · exact @power_one 29761 17 (29761-1) [false,false,false,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 29761)^((29761-1)/2) ≠ 1 :=
      @power_ne_one 29761 17 ((29761-1)/2) [false,false,false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 29761)^((29761-1)/3) ≠ 1 :=
      @power_ne_one 29761 17 ((29761-1)/3) [false,false,false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 29761)^((29761-1)/5) ≠ 1 :=
      @power_ne_one 29761 17 ((29761-1)/5) [false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 29761)^((29761-1)/31) ≠ 1 :=
      @power_ne_one 29761 17 ((29761-1)/31) [false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime31,h31,True.intro⟩

theorem prime30493 : Nat.Prime 30493 := by
  apply prime_of_checked 30493 6 [2,2,3,3,7,11,11] (by decide +kernel)
  · exact @power_one 30493 6 (30493-1) [false,false,true,true,true,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 30493)^((30493-1)/2) ≠ 1 :=
      @power_ne_one 30493 6 ((30493-1)/2) [false,true,true,true,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 30493)^((30493-1)/3) ≠ 1 :=
      @power_ne_one 30493 6 ((30493-1)/3) [false,false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 30493)^((30493-1)/7) ≠ 1 :=
      @power_ne_one 30493 6 ((30493-1)/7) [false,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 30493)^((30493-1)/11) ≠ 1 :=
      @power_ne_one 30493 6 ((30493-1)/11) [false,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime11,h11,prime11,h11,True.intro⟩

theorem prime30727 : Nat.Prime 30727 := by
  apply prime_of_checked 30727 3 [2,3,3,3,569] (by decide +kernel)
  · exact @power_one 30727 3 (30727-1) [false,true,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30727)^((30727-1)/2) ≠ 1 :=
      @power_ne_one 30727 3 ((30727-1)/2) [true,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 30727)^((30727-1)/3) ≠ 1 :=
      @power_ne_one 30727 3 ((30727-1)/3) [false,true,false,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h569 : (3 : ZMod 30727)^((30727-1)/569) ≠ 1 :=
      @power_ne_one 30727 3 ((30727-1)/569) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime569,h569,True.intro⟩

theorem prime30773 : Nat.Prime 30773 := by
  apply prime_of_checked 30773 3 [2,2,7,7,157] (by decide +kernel)
  · exact @power_one 30773 3 (30773-1) [false,false,true,false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30773)^((30773-1)/2) ≠ 1 :=
      @power_ne_one 30773 3 ((30773-1)/2) [false,true,false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 30773)^((30773-1)/7) ≠ 1 :=
      @power_ne_one 30773 3 ((30773-1)/7) [false,false,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (3 : ZMod 30773)^((30773-1)/157) ≠ 1 :=
      @power_ne_one 30773 3 ((30773-1)/157) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,prime157,h157,True.intro⟩

theorem prime34871 : Nat.Prime 34871 := by
  apply prime_of_checked 34871 7 [2,5,11,317] (by decide +kernel)
  · exact @power_one 34871 7 (34871-1) [false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 34871)^((34871-1)/2) ≠ 1 :=
      @power_ne_one 34871 7 ((34871-1)/2) [true,true,false,true,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 34871)^((34871-1)/5) ≠ 1 :=
      @power_ne_one 34871 7 ((34871-1)/5) [false,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 34871)^((34871-1)/11) ≠ 1 :=
      @power_ne_one 34871 7 ((34871-1)/11) [false,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h317 : (7 : ZMod 34871)^((34871-1)/317) ≠ 1 :=
      @power_ne_one 34871 7 ((34871-1)/317) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime317,h317,True.intro⟩

theorem prime35933 : Nat.Prime 35933 := by
  apply prime_of_checked 35933 2 [2,2,13,691] (by decide +kernel)
  · exact @power_one 35933 2 (35933-1) [false,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 35933)^((35933-1)/2) ≠ 1 :=
      @power_ne_one 35933 2 ((35933-1)/2) [false,true,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 35933)^((35933-1)/13) ≠ 1 :=
      @power_ne_one 35933 2 ((35933-1)/13) [false,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h691 : (2 : ZMod 35933)^((35933-1)/691) ≠ 1 :=
      @power_ne_one 35933 2 ((35933-1)/691) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime691,h691,True.intro⟩

theorem prime45523 : Nat.Prime 45523 := by
  apply prime_of_checked 45523 2 [2,3,3,3,3,281] (by decide +kernel)
  · exact @power_one 45523 2 (45523-1) [false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45523)^((45523-1)/2) ≠ 1 :=
      @power_ne_one 45523 2 ((45523-1)/2) [true,false,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 45523)^((45523-1)/3) ≠ 1 :=
      @power_ne_one 45523 2 ((45523-1)/3) [false,true,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 45523)^((45523-1)/281) ≠ 1 :=
      @power_ne_one 45523 2 ((45523-1)/281) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime281,h281,True.intro⟩

theorem prime45707 : Nat.Prime 45707 := by
  apply prime_of_checked 45707 2 [2,22853] (by decide +kernel)
  · exact @power_one 45707 2 (45707-1) [false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45707)^((45707-1)/2) ≠ 1 :=
      @power_ne_one 45707 2 ((45707-1)/2) [true,false,true,false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22853 : (2 : ZMod 45707)^((45707-1)/22853) ≠ 1 :=
      @power_ne_one 45707 2 ((45707-1)/22853) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime22853,h22853,True.intro⟩

theorem prime45833 : Nat.Prime 45833 := by
  apply prime_of_checked 45833 5 [2,2,2,17,337] (by decide +kernel)
  · exact @power_one 45833 5 (45833-1) [false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 45833)^((45833-1)/2) ≠ 1 :=
      @power_ne_one 45833 5 ((45833-1)/2) [false,false,true,false,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 45833)^((45833-1)/17) ≠ 1 :=
      @power_ne_one 45833 5 ((45833-1)/17) [false,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (5 : ZMod 45833)^((45833-1)/337) ≠ 1 :=
      @power_ne_one 45833 5 ((45833-1)/337) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime337,h337,True.intro⟩

theorem prime47093 : Nat.Prime 47093 := by
  apply prime_of_checked 47093 2 [2,2,61,193] (by decide +kernel)
  · exact @power_one 47093 2 (47093-1) [false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 47093)^((47093-1)/2) ≠ 1 :=
      @power_ne_one 47093 2 ((47093-1)/2) [false,true,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 47093)^((47093-1)/61) ≠ 1 :=
      @power_ne_one 47093 2 ((47093-1)/61) [false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (2 : ZMod 47093)^((47093-1)/193) ≠ 1 :=
      @power_ne_one 47093 2 ((47093-1)/193) [false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime61,h61,prime193,h193,True.intro⟩

theorem prime47381 : Nat.Prime 47381 := by
  apply prime_of_checked 47381 2 [2,2,5,23,103] (by decide +kernel)
  · exact @power_one 47381 2 (47381-1) [false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 47381)^((47381-1)/2) ≠ 1 :=
      @power_ne_one 47381 2 ((47381-1)/2) [false,true,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 47381)^((47381-1)/5) ≠ 1 :=
      @power_ne_one 47381 2 ((47381-1)/5) [false,false,true,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 47381)^((47381-1)/23) ≠ 1 :=
      @power_ne_one 47381 2 ((47381-1)/23) [false,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 47381)^((47381-1)/103) ≠ 1 :=
      @power_ne_one 47381 2 ((47381-1)/103) [false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime23,h23,prime103,h103,True.intro⟩

theorem prime48823 : Nat.Prime 48823 := by
  apply prime_of_checked 48823 5 [2,3,79,103] (by decide +kernel)
  · exact @power_one 48823 5 (48823-1) [false,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 48823)^((48823-1)/2) ≠ 1 :=
      @power_ne_one 48823 5 ((48823-1)/2) [true,true,false,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 48823)^((48823-1)/3) ≠ 1 :=
      @power_ne_one 48823 5 ((48823-1)/3) [false,true,false,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 48823)^((48823-1)/79) ≠ 1 :=
      @power_ne_one 48823 5 ((48823-1)/79) [false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 48823)^((48823-1)/103) ≠ 1 :=
      @power_ne_one 48823 5 ((48823-1)/103) [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime79,h79,prime103,h103,True.intro⟩

theorem prime49369 : Nat.Prime 49369 := by
  apply prime_of_checked 49369 13 [2,2,2,3,11,11,17] (by decide +kernel)
  · exact @power_one 49369 13 (49369-1) [false,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 49369)^((49369-1)/2) ≠ 1 :=
      @power_ne_one 49369 13 ((49369-1)/2) [false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 49369)^((49369-1)/3) ≠ 1 :=
      @power_ne_one 49369 13 ((49369-1)/3) [false,false,false,true,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 49369)^((49369-1)/11) ≠ 1 :=
      @power_ne_one 49369 13 ((49369-1)/11) [false,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 49369)^((49369-1)/17) ≠ 1 :=
      @power_ne_one 49369 13 ((49369-1)/17) [false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime11,h11,prime17,h17,True.intro⟩

theorem prime56569 : Nat.Prime 56569 := by
  apply prime_of_checked 56569 11 [2,2,2,3,2357] (by decide +kernel)
  · exact @power_one 56569 11 (56569-1) [false,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 56569)^((56569-1)/2) ≠ 1 :=
      @power_ne_one 56569 11 ((56569-1)/2) [false,false,true,true,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 56569)^((56569-1)/3) ≠ 1 :=
      @power_ne_one 56569 11 ((56569-1)/3) [false,false,false,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2357 : (11 : ZMod 56569)^((56569-1)/2357) ≠ 1 :=
      @power_ne_one 56569 11 ((56569-1)/2357) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2357,h2357,True.intro⟩

theorem prime58657 : Nat.Prime 58657 := by
  apply prime_of_checked 58657 5 [2,2,2,2,2,3,13,47] (by decide +kernel)
  · exact @power_one 58657 5 (58657-1) [false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 58657)^((58657-1)/2) ≠ 1 :=
      @power_ne_one 58657 5 ((58657-1)/2) [false,false,false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 58657)^((58657-1)/3) ≠ 1 :=
      @power_ne_one 58657 5 ((58657-1)/3) [false,false,false,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 58657)^((58657-1)/13) ≠ 1 :=
      @power_ne_one 58657 5 ((58657-1)/13) [false,false,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 58657)^((58657-1)/47) ≠ 1 :=
      @power_ne_one 58657 5 ((58657-1)/47) [false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime47,h47,True.intro⟩

theorem prime58763 : Nat.Prime 58763 := by
  apply prime_of_checked 58763 2 [2,11,2671] (by decide +kernel)
  · exact @power_one 58763 2 (58763-1) [false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 58763)^((58763-1)/2) ≠ 1 :=
      @power_ne_one 58763 2 ((58763-1)/2) [true,false,true,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 58763)^((58763-1)/11) ≠ 1 :=
      @power_ne_one 58763 2 ((58763-1)/11) [false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2671 : (2 : ZMod 58763)^((58763-1)/2671) ≠ 1 :=
      @power_ne_one 58763 2 ((58763-1)/2671) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime2671,h2671,True.intro⟩

theorem prime60631 : Nat.Prime 60631 := by
  apply prime_of_checked 60631 6 [2,3,5,43,47] (by decide +kernel)
  · exact @power_one 60631 6 (60631-1) [false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 60631)^((60631-1)/2) ≠ 1 :=
      @power_ne_one 60631 6 ((60631-1)/2) [true,true,false,true,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 60631)^((60631-1)/3) ≠ 1 :=
      @power_ne_one 60631 6 ((60631-1)/3) [false,true,false,false,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 60631)^((60631-1)/5) ≠ 1 :=
      @power_ne_one 60631 6 ((60631-1)/5) [false,true,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 60631)^((60631-1)/43) ≠ 1 :=
      @power_ne_one 60631 6 ((60631-1)/43) [false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (6 : ZMod 60631)^((60631-1)/47) ≠ 1 :=
      @power_ne_one 60631 6 ((60631-1)/47) [false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime43,h43,prime47,h47,True.intro⟩

theorem prime65033 : Nat.Prime 65033 := by
  apply prime_of_checked 65033 3 [2,2,2,11,739] (by decide +kernel)
  · exact @power_one 65033 3 (65033-1) [false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 65033)^((65033-1)/2) ≠ 1 :=
      @power_ne_one 65033 3 ((65033-1)/2) [false,false,true,false,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 65033)^((65033-1)/11) ≠ 1 :=
      @power_ne_one 65033 3 ((65033-1)/11) [false,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h739 : (3 : ZMod 65033)^((65033-1)/739) ≠ 1 :=
      @power_ne_one 65033 3 ((65033-1)/739) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime739,h739,True.intro⟩

theorem prime68581 : Nat.Prime 68581 := by
  apply prime_of_checked 68581 6 [2,2,3,3,3,5,127] (by decide +kernel)
  · exact @power_one 68581 6 (68581-1) [false,false,true,false,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 68581)^((68581-1)/2) ≠ 1 :=
      @power_ne_one 68581 6 ((68581-1)/2) [false,true,false,false,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 68581)^((68581-1)/3) ≠ 1 :=
      @power_ne_one 68581 6 ((68581-1)/3) [false,false,true,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 68581)^((68581-1)/5) ≠ 1 :=
      @power_ne_one 68581 6 ((68581-1)/5) [false,false,true,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (6 : ZMod 68581)^((68581-1)/127) ≠ 1 :=
      @power_ne_one 68581 6 ((68581-1)/127) [false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime127,h127,True.intro⟩

theorem prime71711 : Nat.Prime 71711 := by
  apply prime_of_checked 71711 17 [2,5,71,101] (by decide +kernel)
  · exact @power_one 71711 17 (71711-1) [false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 71711)^((71711-1)/2) ≠ 1 :=
      @power_ne_one 71711 17 ((71711-1)/2) [true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 71711)^((71711-1)/5) ≠ 1 :=
      @power_ne_one 71711 17 ((71711-1)/5) [false,true,true,false,false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (17 : ZMod 71711)^((71711-1)/71) ≠ 1 :=
      @power_ne_one 71711 17 ((71711-1)/71) [false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (17 : ZMod 71711)^((71711-1)/101) ≠ 1 :=
      @power_ne_one 71711 17 ((71711-1)/101) [false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime71,h71,prime101,h101,True.intro⟩

end A154258.ThreePrime327583
