import Mathlib
import ThreePrime71503C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime13751 : Nat.Prime 13751 := by
  apply prime_of_checked 13751 11 [2,5,5,5,5,11] (by decide +kernel)
  · exact @power_one 13751 11 (13751-1) [false,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 13751)^((13751-1)/2) ≠ 1 :=
      @power_ne_one 13751 11 ((13751-1)/2) [true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 13751)^((13751-1)/5) ≠ 1 :=
      @power_ne_one 13751 11 ((13751-1)/5) [false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 13751)^((13751-1)/11) ≠ 1 :=
      @power_ne_one 13751 11 ((13751-1)/11) [false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime5,h5,prime11,h11,True.intro⟩

theorem prime13781 : Nat.Prime 13781 := by
  apply prime_of_checked 13781 7 [2,2,5,13,53] (by decide +kernel)
  · exact @power_one 13781 7 (13781-1) [false,false,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 13781)^((13781-1)/2) ≠ 1 :=
      @power_ne_one 13781 7 ((13781-1)/2) [false,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 13781)^((13781-1)/5) ≠ 1 :=
      @power_ne_one 13781 7 ((13781-1)/5) [false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 13781)^((13781-1)/13) ≠ 1 :=
      @power_ne_one 13781 7 ((13781-1)/13) [false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (7 : ZMod 13781)^((13781-1)/53) ≠ 1 :=
      @power_ne_one 13781 7 ((13781-1)/53) [false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime13,h13,prime53,h53,True.intro⟩

theorem prime15907 : Nat.Prime 15907 := by
  apply prime_of_checked 15907 2 [2,3,11,241] (by decide +kernel)
  · exact @power_one 15907 2 (15907-1) [false,true,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15907)^((15907-1)/2) ≠ 1 :=
      @power_ne_one 15907 2 ((15907-1)/2) [true,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15907)^((15907-1)/3) ≠ 1 :=
      @power_ne_one 15907 2 ((15907-1)/3) [false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 15907)^((15907-1)/11) ≠ 1 :=
      @power_ne_one 15907 2 ((15907-1)/11) [false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 15907)^((15907-1)/241) ≠ 1 :=
      @power_ne_one 15907 2 ((15907-1)/241) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime241,h241,True.intro⟩

theorem prime16223 : Nat.Prime 16223 := by
  apply prime_of_checked 16223 5 [2,8111] (by decide +kernel)
  · exact @power_one 16223 5 (16223-1) [false,true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 16223)^((16223-1)/2) ≠ 1 :=
      @power_ne_one 16223 5 ((16223-1)/2) [true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8111 : (5 : ZMod 16223)^((16223-1)/8111) ≠ 1 :=
      @power_ne_one 16223 5 ((16223-1)/8111) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime8111,h8111,True.intro⟩

theorem prime16561 : Nat.Prime 16561 := by
  apply prime_of_checked 16561 7 [2,2,2,2,3,3,5,23] (by decide +kernel)
  · exact @power_one 16561 7 (16561-1) [false,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 16561)^((16561-1)/2) ≠ 1 :=
      @power_ne_one 16561 7 ((16561-1)/2) [false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 16561)^((16561-1)/3) ≠ 1 :=
      @power_ne_one 16561 7 ((16561-1)/3) [false,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 16561)^((16561-1)/5) ≠ 1 :=
      @power_ne_one 16561 7 ((16561-1)/5) [false,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 16561)^((16561-1)/23) ≠ 1 :=
      @power_ne_one 16561 7 ((16561-1)/23) [false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime23,h23,True.intro⟩

theorem prime16889 : Nat.Prime 16889 := by
  apply prime_of_checked 16889 3 [2,2,2,2111] (by decide +kernel)
  · exact @power_one 16889 3 (16889-1) [false,false,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 16889)^((16889-1)/2) ≠ 1 :=
      @power_ne_one 16889 3 ((16889-1)/2) [false,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2111 : (3 : ZMod 16889)^((16889-1)/2111) ≠ 1 :=
      @power_ne_one 16889 3 ((16889-1)/2111) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2111,h2111,True.intro⟩

theorem prime17299 : Nat.Prime 17299 := by
  apply prime_of_checked 17299 2 [2,3,3,31,31] (by decide +kernel)
  · exact @power_one 17299 2 (17299-1) [false,true,false,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 17299)^((17299-1)/2) ≠ 1 :=
      @power_ne_one 17299 2 ((17299-1)/2) [true,false,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17299)^((17299-1)/3) ≠ 1 :=
      @power_ne_one 17299 2 ((17299-1)/3) [false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 17299)^((17299-1)/31) ≠ 1 :=
      @power_ne_one 17299 2 ((17299-1)/31) [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime31,h31,prime31,h31,True.intro⟩

theorem prime18041 : Nat.Prime 18041 := by
  apply prime_of_checked 18041 3 [2,2,2,5,11,41] (by decide +kernel)
  · exact @power_one 18041 3 (18041-1) [false,false,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 18041)^((18041-1)/2) ≠ 1 :=
      @power_ne_one 18041 3 ((18041-1)/2) [false,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 18041)^((18041-1)/5) ≠ 1 :=
      @power_ne_one 18041 3 ((18041-1)/5) [false,false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 18041)^((18041-1)/11) ≠ 1 :=
      @power_ne_one 18041 3 ((18041-1)/11) [false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 18041)^((18041-1)/41) ≠ 1 :=
      @power_ne_one 18041 3 ((18041-1)/41) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime41,h41,True.intro⟩

theorem prime18043 : Nat.Prime 18043 := by
  apply prime_of_checked 18043 2 [2,3,31,97] (by decide +kernel)
  · exact @power_one 18043 2 (18043-1) [false,true,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 18043)^((18043-1)/2) ≠ 1 :=
      @power_ne_one 18043 2 ((18043-1)/2) [true,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 18043)^((18043-1)/3) ≠ 1 :=
      @power_ne_one 18043 2 ((18043-1)/3) [false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 18043)^((18043-1)/31) ≠ 1 :=
      @power_ne_one 18043 2 ((18043-1)/31) [false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 18043)^((18043-1)/97) ≠ 1 :=
      @power_ne_one 18043 2 ((18043-1)/97) [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime31,h31,prime97,h97,True.intro⟩

theorem prime19211 : Nat.Prime 19211 := by
  apply prime_of_checked 19211 6 [2,5,17,113] (by decide +kernel)
  · exact @power_one 19211 6 (19211-1) [false,true,false,true,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 19211)^((19211-1)/2) ≠ 1 :=
      @power_ne_one 19211 6 ((19211-1)/2) [true,false,true,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 19211)^((19211-1)/5) ≠ 1 :=
      @power_ne_one 19211 6 ((19211-1)/5) [false,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 19211)^((19211-1)/17) ≠ 1 :=
      @power_ne_one 19211 6 ((19211-1)/17) [false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (6 : ZMod 19211)^((19211-1)/113) ≠ 1 :=
      @power_ne_one 19211 6 ((19211-1)/113) [false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime17,h17,prime113,h113,True.intro⟩

theorem prime19379 : Nat.Prime 19379 := by
  apply prime_of_checked 19379 2 [2,9689] (by decide +kernel)
  · exact @power_one 19379 2 (19379-1) [false,true,false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19379)^((19379-1)/2) ≠ 1 :=
      @power_ne_one 19379 2 ((19379-1)/2) [true,false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9689 : (2 : ZMod 19379)^((19379-1)/9689) ≠ 1 :=
      @power_ne_one 19379 2 ((19379-1)/9689) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime9689,h9689,True.intro⟩

theorem prime20051 : Nat.Prime 20051 := by
  apply prime_of_checked 20051 2 [2,5,5,401] (by decide +kernel)
  · exact @power_one 20051 2 (20051-1) [false,true,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 20051)^((20051-1)/2) ≠ 1 :=
      @power_ne_one 20051 2 ((20051-1)/2) [true,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 20051)^((20051-1)/5) ≠ 1 :=
      @power_ne_one 20051 2 ((20051-1)/5) [false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h401 : (2 : ZMod 20051)^((20051-1)/401) ≠ 1 :=
      @power_ne_one 20051 2 ((20051-1)/401) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime401,h401,True.intro⟩

theorem prime21143 : Nat.Prime 21143 := by
  apply prime_of_checked 21143 10 [2,11,31,31] (by decide +kernel)
  · exact @power_one 21143 10 (21143-1) [false,true,true,false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 21143)^((21143-1)/2) ≠ 1 :=
      @power_ne_one 21143 10 ((21143-1)/2) [true,true,false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 21143)^((21143-1)/11) ≠ 1 :=
      @power_ne_one 21143 10 ((21143-1)/11) [false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (10 : ZMod 21143)^((21143-1)/31) ≠ 1 :=
      @power_ne_one 21143 10 ((21143-1)/31) [false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime31,h31,prime31,h31,True.intro⟩

theorem prime21283 : Nat.Prime 21283 := by
  apply prime_of_checked 21283 11 [2,3,3547] (by decide +kernel)
  · exact @power_one 21283 11 (21283-1) [false,true,false,false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 21283)^((21283-1)/2) ≠ 1 :=
      @power_ne_one 21283 11 ((21283-1)/2) [true,false,false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 21283)^((21283-1)/3) ≠ 1 :=
      @power_ne_one 21283 11 ((21283-1)/3) [false,true,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3547 : (11 : ZMod 21283)^((21283-1)/3547) ≠ 1 :=
      @power_ne_one 21283 11 ((21283-1)/3547) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3547,h3547,True.intro⟩

theorem prime22093 : Nat.Prime 22093 := by
  apply prime_of_checked 22093 6 [2,2,3,7,263] (by decide +kernel)
  · exact @power_one 22093 6 (22093-1) [false,false,true,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 22093)^((22093-1)/2) ≠ 1 :=
      @power_ne_one 22093 6 ((22093-1)/2) [false,true,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 22093)^((22093-1)/3) ≠ 1 :=
      @power_ne_one 22093 6 ((22093-1)/3) [false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 22093)^((22093-1)/7) ≠ 1 :=
      @power_ne_one 22093 6 ((22093-1)/7) [false,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (6 : ZMod 22093)^((22093-1)/263) ≠ 1 :=
      @power_ne_one 22093 6 ((22093-1)/263) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime263,h263,True.intro⟩

theorem prime23977 : Nat.Prime 23977 := by
  apply prime_of_checked 23977 5 [2,2,2,3,3,3,3,37] (by decide +kernel)
  · exact @power_one 23977 5 (23977-1) [false,false,false,true,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 23977)^((23977-1)/2) ≠ 1 :=
      @power_ne_one 23977 5 ((23977-1)/2) [false,false,true,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23977)^((23977-1)/3) ≠ 1 :=
      @power_ne_one 23977 5 ((23977-1)/3) [false,false,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 23977)^((23977-1)/37) ≠ 1 :=
      @power_ne_one 23977 5 ((23977-1)/37) [false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime37,h37,True.intro⟩

theorem prime24677 : Nat.Prime 24677 := by
  apply prime_of_checked 24677 2 [2,2,31,199] (by decide +kernel)
  · exact @power_one 24677 2 (24677-1) [false,false,true,false,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24677)^((24677-1)/2) ≠ 1 :=
      @power_ne_one 24677 2 ((24677-1)/2) [false,true,false,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 24677)^((24677-1)/31) ≠ 1 :=
      @power_ne_one 24677 2 ((24677-1)/31) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 24677)^((24677-1)/199) ≠ 1 :=
      @power_ne_one 24677 2 ((24677-1)/199) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime31,h31,prime199,h199,True.intro⟩

theorem prime26119 : Nat.Prime 26119 := by
  apply prime_of_checked 26119 3 [2,3,3,1451] (by decide +kernel)
  · exact @power_one 26119 3 (26119-1) [false,true,true,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 26119)^((26119-1)/2) ≠ 1 :=
      @power_ne_one 26119 3 ((26119-1)/2) [true,true,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 26119)^((26119-1)/3) ≠ 1 :=
      @power_ne_one 26119 3 ((26119-1)/3) [false,true,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1451 : (3 : ZMod 26119)^((26119-1)/1451) ≠ 1 :=
      @power_ne_one 26119 3 ((26119-1)/1451) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime1451,h1451,True.intro⟩

theorem prime32143 : Nat.Prime 32143 := by
  apply prime_of_checked 32143 6 [2,3,11,487] (by decide +kernel)
  · exact @power_one 32143 6 (32143-1) [false,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 32143)^((32143-1)/2) ≠ 1 :=
      @power_ne_one 32143 6 ((32143-1)/2) [true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 32143)^((32143-1)/3) ≠ 1 :=
      @power_ne_one 32143 6 ((32143-1)/3) [false,true,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 32143)^((32143-1)/11) ≠ 1 :=
      @power_ne_one 32143 6 ((32143-1)/11) [false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h487 : (6 : ZMod 32143)^((32143-1)/487) ≠ 1 :=
      @power_ne_one 32143 6 ((32143-1)/487) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime487,h487,True.intro⟩

theorem prime35117 : Nat.Prime 35117 := by
  apply prime_of_checked 35117 2 [2,2,8779] (by decide +kernel)
  · exact @power_one 35117 2 (35117-1) [false,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 35117)^((35117-1)/2) ≠ 1 :=
      @power_ne_one 35117 2 ((35117-1)/2) [false,true,true,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8779 : (2 : ZMod 35117)^((35117-1)/8779) ≠ 1 :=
      @power_ne_one 35117 2 ((35117-1)/8779) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime8779,h8779,True.intro⟩

theorem prime35617 : Nat.Prime 35617 := by
  apply prime_of_checked 35617 11 [2,2,2,2,2,3,7,53] (by decide +kernel)
  · exact @power_one 35617 11 (35617-1) [false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 35617)^((35617-1)/2) ≠ 1 :=
      @power_ne_one 35617 11 ((35617-1)/2) [false,false,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 35617)^((35617-1)/3) ≠ 1 :=
      @power_ne_one 35617 11 ((35617-1)/3) [false,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 35617)^((35617-1)/7) ≠ 1 :=
      @power_ne_one 35617 11 ((35617-1)/7) [false,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (11 : ZMod 35617)^((35617-1)/53) ≠ 1 :=
      @power_ne_one 35617 11 ((35617-1)/53) [false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime53,h53,True.intro⟩

theorem prime40529 : Nat.Prime 40529 := by
  apply prime_of_checked 40529 3 [2,2,2,2,17,149] (by decide +kernel)
  · exact @power_one 40529 3 (40529-1) [false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 40529)^((40529-1)/2) ≠ 1 :=
      @power_ne_one 40529 3 ((40529-1)/2) [false,false,false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 40529)^((40529-1)/17) ≠ 1 :=
      @power_ne_one 40529 3 ((40529-1)/17) [false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 40529)^((40529-1)/149) ≠ 1 :=
      @power_ne_one 40529 3 ((40529-1)/149) [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime149,h149,True.intro⟩

theorem prime41161 : Nat.Prime 41161 := by
  apply prime_of_checked 41161 22 [2,2,2,3,5,7,7,7] (by decide +kernel)
  · exact @power_one 41161 22 (41161-1) [false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (22 : ZMod 41161)^((41161-1)/2) ≠ 1 :=
      @power_ne_one 41161 22 ((41161-1)/2) [false,false,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 41161)^((41161-1)/3) ≠ 1 :=
      @power_ne_one 41161 22 ((41161-1)/3) [false,false,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 41161)^((41161-1)/5) ≠ 1 :=
      @power_ne_one 41161 22 ((41161-1)/5) [false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (22 : ZMod 41161)^((41161-1)/7) ≠ 1 :=
      @power_ne_one 41161 22 ((41161-1)/7) [false,false,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime7,h7,True.intro⟩

theorem prime45361 : Nat.Prime 45361 := by
  apply prime_of_checked 45361 11 [2,2,2,2,3,3,3,3,5,7] (by decide +kernel)
  · exact @power_one 45361 11 (45361-1) [false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 45361)^((45361-1)/2) ≠ 1 :=
      @power_ne_one 45361 11 ((45361-1)/2) [false,false,false,true,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 45361)^((45361-1)/3) ≠ 1 :=
      @power_ne_one 45361 11 ((45361-1)/3) [false,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 45361)^((45361-1)/5) ≠ 1 :=
      @power_ne_one 45361 11 ((45361-1)/5) [false,false,false,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 45361)^((45361-1)/7) ≠ 1 :=
      @power_ne_one 45361 11 ((45361-1)/7) [false,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,True.intro⟩

theorem prime49741 : Nat.Prime 49741 := by
  apply prime_of_checked 49741 2 [2,2,3,5,829] (by decide +kernel)
  · exact @power_one 49741 2 (49741-1) [false,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 49741)^((49741-1)/2) ≠ 1 :=
      @power_ne_one 49741 2 ((49741-1)/2) [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 49741)^((49741-1)/3) ≠ 1 :=
      @power_ne_one 49741 2 ((49741-1)/3) [false,false,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 49741)^((49741-1)/5) ≠ 1 :=
      @power_ne_one 49741 2 ((49741-1)/5) [false,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h829 : (2 : ZMod 49741)^((49741-1)/829) ≠ 1 :=
      @power_ne_one 49741 2 ((49741-1)/829) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime829,h829,True.intro⟩

theorem prime50377 : Nat.Prime 50377 := by
  apply prime_of_checked 50377 5 [2,2,2,3,2099] (by decide +kernel)
  · exact @power_one 50377 5 (50377-1) [false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 50377)^((50377-1)/2) ≠ 1 :=
      @power_ne_one 50377 5 ((50377-1)/2) [false,false,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 50377)^((50377-1)/3) ≠ 1 :=
      @power_ne_one 50377 5 ((50377-1)/3) [false,false,false,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2099 : (5 : ZMod 50377)^((50377-1)/2099) ≠ 1 :=
      @power_ne_one 50377 5 ((50377-1)/2099) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2099,h2099,True.intro⟩

theorem prime50551 : Nat.Prime 50551 := by
  apply prime_of_checked 50551 3 [2,3,5,5,337] (by decide +kernel)
  · exact @power_one 50551 3 (50551-1) [false,true,true,false,true,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 50551)^((50551-1)/2) ≠ 1 :=
      @power_ne_one 50551 3 ((50551-1)/2) [true,true,false,true,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 50551)^((50551-1)/3) ≠ 1 :=
      @power_ne_one 50551 3 ((50551-1)/3) [false,true,false,false,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 50551)^((50551-1)/5) ≠ 1 :=
      @power_ne_one 50551 3 ((50551-1)/5) [false,true,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (3 : ZMod 50551)^((50551-1)/337) ≠ 1 :=
      @power_ne_one 50551 3 ((50551-1)/337) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime337,h337,True.intro⟩

theorem prime50707 : Nat.Prime 50707 := by
  apply prime_of_checked 50707 3 [2,3,3,3,3,313] (by decide +kernel)
  · exact @power_one 50707 3 (50707-1) [false,true,false,false,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 50707)^((50707-1)/2) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/2) [true,false,false,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 50707)^((50707-1)/3) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/3) [false,true,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 50707)^((50707-1)/313) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/313) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime313,h313,True.intro⟩

theorem prime51431 : Nat.Prime 51431 := by
  apply prime_of_checked 51431 7 [2,5,37,139] (by decide +kernel)
  · exact @power_one 51431 7 (51431-1) [false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 51431)^((51431-1)/2) ≠ 1 :=
      @power_ne_one 51431 7 ((51431-1)/2) [true,true,false,false,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 51431)^((51431-1)/5) ≠ 1 :=
      @power_ne_one 51431 7 ((51431-1)/5) [false,true,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 51431)^((51431-1)/37) ≠ 1 :=
      @power_ne_one 51431 7 ((51431-1)/37) [false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (7 : ZMod 51431)^((51431-1)/139) ≠ 1 :=
      @power_ne_one 51431 7 ((51431-1)/139) [false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime37,h37,prime139,h139,True.intro⟩

theorem prime56713 : Nat.Prime 56713 := by
  apply prime_of_checked 56713 5 [2,2,2,3,17,139] (by decide +kernel)
  · exact @power_one 56713 5 (56713-1) [false,false,false,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 56713)^((56713-1)/2) ≠ 1 :=
      @power_ne_one 56713 5 ((56713-1)/2) [false,false,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 56713)^((56713-1)/3) ≠ 1 :=
      @power_ne_one 56713 5 ((56713-1)/3) [false,false,false,true,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 56713)^((56713-1)/17) ≠ 1 :=
      @power_ne_one 56713 5 ((56713-1)/17) [false,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 56713)^((56713-1)/139) ≠ 1 :=
      @power_ne_one 56713 5 ((56713-1)/139) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime139,h139,True.intro⟩

theorem prime65563 : Nat.Prime 65563 := by
  apply prime_of_checked 65563 3 [2,3,7,7,223] (by decide +kernel)
  · exact @power_one 65563 3 (65563-1) [false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 65563)^((65563-1)/2) ≠ 1 :=
      @power_ne_one 65563 3 ((65563-1)/2) [true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 65563)^((65563-1)/3) ≠ 1 :=
      @power_ne_one 65563 3 ((65563-1)/3) [false,true,true,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 65563)^((65563-1)/7) ≠ 1 :=
      @power_ne_one 65563 3 ((65563-1)/7) [false,true,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h223 : (3 : ZMod 65563)^((65563-1)/223) ≠ 1 :=
      @power_ne_one 65563 3 ((65563-1)/223) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime223,h223,True.intro⟩

theorem prime66347 : Nat.Prime 66347 := by
  apply prime_of_checked 66347 2 [2,7,7,677] (by decide +kernel)
  · exact @power_one 66347 2 (66347-1) [false,true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 66347)^((66347-1)/2) ≠ 1 :=
      @power_ne_one 66347 2 ((66347-1)/2) [true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 66347)^((66347-1)/7) ≠ 1 :=
      @power_ne_one 66347 2 ((66347-1)/7) [false,true,true,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h677 : (2 : ZMod 66347)^((66347-1)/677) ≠ 1 :=
      @power_ne_one 66347 2 ((66347-1)/677) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime677,h677,True.intro⟩

theorem prime71503 : Nat.Prime 71503 := by
  apply prime_of_checked 71503 3 [2,3,17,701] (by decide +kernel)
  · exact @power_one 71503 3 (71503-1) [false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 71503)^((71503-1)/2) ≠ 1 :=
      @power_ne_one 71503 3 ((71503-1)/2) [true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 71503)^((71503-1)/3) ≠ 1 :=
      @power_ne_one 71503 3 ((71503-1)/3) [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 71503)^((71503-1)/17) ≠ 1 :=
      @power_ne_one 71503 3 ((71503-1)/17) [false,true,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h701 : (3 : ZMod 71503)^((71503-1)/701) ≠ 1 :=
      @power_ne_one 71503 3 ((71503-1)/701) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime701,h701,True.intro⟩

theorem prime84659 : Nat.Prime 84659 := by
  apply prime_of_checked 84659 2 [2,7,6047] (by decide +kernel)
  · exact @power_one 84659 2 (84659-1) [false,true,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 84659)^((84659-1)/2) ≠ 1 :=
      @power_ne_one 84659 2 ((84659-1)/2) [true,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 84659)^((84659-1)/7) ≠ 1 :=
      @power_ne_one 84659 2 ((84659-1)/7) [false,true,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6047 : (2 : ZMod 84659)^((84659-1)/6047) ≠ 1 :=
      @power_ne_one 84659 2 ((84659-1)/6047) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime6047,h6047,True.intro⟩

theorem prime92557 : Nat.Prime 92557 := by
  apply prime_of_checked 92557 2 [2,2,3,3,3,857] (by decide +kernel)
  · exact @power_one 92557 2 (92557-1) [false,false,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 92557)^((92557-1)/2) ≠ 1 :=
      @power_ne_one 92557 2 ((92557-1)/2) [false,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 92557)^((92557-1)/3) ≠ 1 :=
      @power_ne_one 92557 2 ((92557-1)/3) [false,false,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h857 : (2 : ZMod 92557)^((92557-1)/857) ≠ 1 :=
      @power_ne_one 92557 2 ((92557-1)/857) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime857,h857,True.intro⟩

theorem prime96557 : Nat.Prime 96557 := by
  apply prime_of_checked 96557 2 [2,2,101,239] (by decide +kernel)
  · exact @power_one 96557 2 (96557-1) [false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 96557)^((96557-1)/2) ≠ 1 :=
      @power_ne_one 96557 2 ((96557-1)/2) [false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 96557)^((96557-1)/101) ≠ 1 :=
      @power_ne_one 96557 2 ((96557-1)/101) [false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 96557)^((96557-1)/239) ≠ 1 :=
      @power_ne_one 96557 2 ((96557-1)/239) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime101,h101,prime239,h239,True.intro⟩

theorem prime97847 : Nat.Prime 97847 := by
  apply prime_of_checked 97847 5 [2,7,29,241] (by decide +kernel)
  · exact @power_one 97847 5 (97847-1) [false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 97847)^((97847-1)/2) ≠ 1 :=
      @power_ne_one 97847 5 ((97847-1)/2) [true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 97847)^((97847-1)/7) ≠ 1 :=
      @power_ne_one 97847 5 ((97847-1)/7) [false,true,false,true,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 97847)^((97847-1)/29) ≠ 1 :=
      @power_ne_one 97847 5 ((97847-1)/29) [false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h241 : (5 : ZMod 97847)^((97847-1)/241) ≠ 1 :=
      @power_ne_one 97847 5 ((97847-1)/241) [false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime29,h29,prime241,h241,True.intro⟩

theorem prime98909 : Nat.Prime 98909 := by
  apply prime_of_checked 98909 2 [2,2,79,313] (by decide +kernel)
  · exact @power_one 98909 2 (98909-1) [false,false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 98909)^((98909-1)/2) ≠ 1 :=
      @power_ne_one 98909 2 ((98909-1)/2) [false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 98909)^((98909-1)/79) ≠ 1 :=
      @power_ne_one 98909 2 ((98909-1)/79) [false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 98909)^((98909-1)/313) ≠ 1 :=
      @power_ne_one 98909 2 ((98909-1)/313) [false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime79,h79,prime313,h313,True.intro⟩

theorem prime99139 : Nat.Prime 99139 := by
  apply prime_of_checked 99139 2 [2,3,13,31,41] (by decide +kernel)
  · exact @power_one 99139 2 (99139-1) [false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99139)^((99139-1)/2) ≠ 1 :=
      @power_ne_one 99139 2 ((99139-1)/2) [true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99139)^((99139-1)/3) ≠ 1 :=
      @power_ne_one 99139 2 ((99139-1)/3) [false,true,true,false,true,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 99139)^((99139-1)/13) ≠ 1 :=
      @power_ne_one 99139 2 ((99139-1)/13) [false,true,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 99139)^((99139-1)/31) ≠ 1 :=
      @power_ne_one 99139 2 ((99139-1)/31) [false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 99139)^((99139-1)/41) ≠ 1 :=
      @power_ne_one 99139 2 ((99139-1)/41) [false,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime31,h31,prime41,h41,True.intro⟩

theorem prime109621 : Nat.Prime 109621 := by
  apply prime_of_checked 109621 10 [2,2,3,3,3,5,7,29] (by decide +kernel)
  · exact @power_one 109621 10 (109621-1) [false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 109621)^((109621-1)/2) ≠ 1 :=
      @power_ne_one 109621 10 ((109621-1)/2) [false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 109621)^((109621-1)/3) ≠ 1 :=
      @power_ne_one 109621 10 ((109621-1)/3) [false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 109621)^((109621-1)/5) ≠ 1 :=
      @power_ne_one 109621 10 ((109621-1)/5) [false,false,true,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 109621)^((109621-1)/7) ≠ 1 :=
      @power_ne_one 109621 10 ((109621-1)/7) [false,false,true,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (10 : ZMod 109621)^((109621-1)/29) ≠ 1 :=
      @power_ne_one 109621 10 ((109621-1)/29) [false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime29,h29,True.intro⟩

end A154258.ThreePrime71503
