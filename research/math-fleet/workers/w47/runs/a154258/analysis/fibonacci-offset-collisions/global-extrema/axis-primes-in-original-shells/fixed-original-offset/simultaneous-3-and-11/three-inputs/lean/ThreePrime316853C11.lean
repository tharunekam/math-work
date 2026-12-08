import Mathlib
import ThreePrime316853C10
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime100332577633 : Nat.Prime 100332577633 := by
  apply prime_of_checked 100332577633 5 [2,2,2,2,2,3,7,23,23,282239] (by decide +kernel)
  · exact @power_one 100332577633 5 (100332577633-1) [false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100332577633)^((100332577633-1)/2) ≠ 1 :=
      @power_ne_one 100332577633 5 ((100332577633-1)/2) [false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100332577633)^((100332577633-1)/3) ≠ 1 :=
      @power_ne_one 100332577633 5 ((100332577633-1)/3) [false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 100332577633)^((100332577633-1)/7) ≠ 1 :=
      @power_ne_one 100332577633 5 ((100332577633-1)/7) [false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 100332577633)^((100332577633-1)/23) ≠ 1 :=
      @power_ne_one 100332577633 5 ((100332577633-1)/23) [false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h282239 : (5 : ZMod 100332577633)^((100332577633-1)/282239) ≠ 1 :=
      @power_ne_one 100332577633 5 ((100332577633-1)/282239) [false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime23,h23,prime282239,h282239,True.intro⟩

theorem prime100349226347 : Nat.Prime 100349226347 := by
  apply prime_of_checked 100349226347 2 [2,41,499,1399,1753] (by decide +kernel)
  · exact @power_one 100349226347 2 (100349226347-1) [false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100349226347)^((100349226347-1)/2) ≠ 1 :=
      @power_ne_one 100349226347 2 ((100349226347-1)/2) [true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 100349226347)^((100349226347-1)/41) ≠ 1 :=
      @power_ne_one 100349226347 2 ((100349226347-1)/41) [false,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h499 : (2 : ZMod 100349226347)^((100349226347-1)/499) ≠ 1 :=
      @power_ne_one 100349226347 2 ((100349226347-1)/499) [false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1399 : (2 : ZMod 100349226347)^((100349226347-1)/1399) ≠ 1 :=
      @power_ne_one 100349226347 2 ((100349226347-1)/1399) [false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1753 : (2 : ZMod 100349226347)^((100349226347-1)/1753) ≠ 1 :=
      @power_ne_one 100349226347 2 ((100349226347-1)/1753) [false,true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime499,h499,prime1399,h1399,prime1753,h1753,True.intro⟩

theorem prime100349226371 : Nat.Prime 100349226371 := by
  apply prime_of_checked 100349226371 2 [2,5,19,463,1140721] (by decide +kernel)
  · exact @power_one 100349226371 2 (100349226371-1) [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100349226371)^((100349226371-1)/2) ≠ 1 :=
      @power_ne_one 100349226371 2 ((100349226371-1)/2) [true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 100349226371)^((100349226371-1)/5) ≠ 1 :=
      @power_ne_one 100349226371 2 ((100349226371-1)/5) [false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 100349226371)^((100349226371-1)/19) ≠ 1 :=
      @power_ne_one 100349226371 2 ((100349226371-1)/19) [false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h463 : (2 : ZMod 100349226371)^((100349226371-1)/463) ≠ 1 :=
      @power_ne_one 100349226371 2 ((100349226371-1)/463) [false,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1140721 : (2 : ZMod 100349226371)^((100349226371-1)/1140721) ≠ 1 :=
      @power_ne_one 100349226371 2 ((100349226371-1)/1140721) [false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime19,h19,prime463,h463,prime1140721,h1140721,True.intro⟩

theorem prime100350047449 : Nat.Prime 100350047449 := by
  apply prime_of_checked 100350047449 17 [2,2,2,3,3,3,7,7,7,1354471] (by decide +kernel)
  · exact @power_one 100350047449 17 (100350047449-1) [false,false,false,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 100350047449)^((100350047449-1)/2) ≠ 1 :=
      @power_ne_one 100350047449 17 ((100350047449-1)/2) [false,false,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 100350047449)^((100350047449-1)/3) ≠ 1 :=
      @power_ne_one 100350047449 17 ((100350047449-1)/3) [false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 100350047449)^((100350047449-1)/7) ≠ 1 :=
      @power_ne_one 100350047449 17 ((100350047449-1)/7) [false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1354471 : (17 : ZMod 100350047449)^((100350047449-1)/1354471) ≠ 1 :=
      @power_ne_one 100350047449 17 ((100350047449-1)/1354471) [false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime7,h7,prime1354471,h1354471,True.intro⟩

theorem prime100350058379 : Nat.Prime 100350058379 := by
  apply prime_of_checked 100350058379 2 [2,311,161334499] (by decide +kernel)
  · exact @power_one 100350058379 2 (100350058379-1) [false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100350058379)^((100350058379-1)/2) ≠ 1 :=
      @power_ne_one 100350058379 2 ((100350058379-1)/2) [true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 100350058379)^((100350058379-1)/311) ≠ 1 :=
      @power_ne_one 100350058379 2 ((100350058379-1)/311) [false,true,true,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h161334499 : (2 : ZMod 100350058379)^((100350058379-1)/161334499) ≠ 1 :=
      @power_ne_one 100350058379 2 ((100350058379-1)/161334499) [false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime311,h311,prime161334499,h161334499,True.intro⟩

theorem prime100356363343 : Nat.Prime 100356363343 := by
  apply prime_of_checked 100356363343 3 [2,3,3,3,1858451173] (by decide +kernel)
  · exact @power_one 100356363343 3 (100356363343-1) [false,true,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100356363343)^((100356363343-1)/2) ≠ 1 :=
      @power_ne_one 100356363343 3 ((100356363343-1)/2) [true,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100356363343)^((100356363343-1)/3) ≠ 1 :=
      @power_ne_one 100356363343 3 ((100356363343-1)/3) [false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1858451173 : (3 : ZMod 100356363343)^((100356363343-1)/1858451173) ≠ 1 :=
      @power_ne_one 100356363343 3 ((100356363343-1)/1858451173) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime1858451173,h1858451173,True.intro⟩

theorem prime100356735463 : Nat.Prime 100356735463 := by
  apply prime_of_checked 100356735463 3 [2,3,59,181,1566263] (by decide +kernel)
  · exact @power_one 100356735463 3 (100356735463-1) [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100356735463)^((100356735463-1)/2) ≠ 1 :=
      @power_ne_one 100356735463 3 ((100356735463-1)/2) [true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100356735463)^((100356735463-1)/3) ≠ 1 :=
      @power_ne_one 100356735463 3 ((100356735463-1)/3) [false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 100356735463)^((100356735463-1)/59) ≠ 1 :=
      @power_ne_one 100356735463 3 ((100356735463-1)/59) [false,true,false,false,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 100356735463)^((100356735463-1)/181) ≠ 1 :=
      @power_ne_one 100356735463 3 ((100356735463-1)/181) [false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1566263 : (3 : ZMod 100356735463)^((100356735463-1)/1566263) ≠ 1 :=
      @power_ne_one 100356735463 3 ((100356735463-1)/1566263) [false,true,false,true,false,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime59,h59,prime181,h181,prime1566263,h1566263,True.intro⟩

theorem prime100374818273 : Nat.Prime 100374818273 := by
  apply prime_of_checked 100374818273 3 [2,2,2,2,2,67,167,280339] (by decide +kernel)
  · exact @power_one 100374818273 3 (100374818273-1) [false,false,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100374818273)^((100374818273-1)/2) ≠ 1 :=
      @power_ne_one 100374818273 3 ((100374818273-1)/2) [false,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 100374818273)^((100374818273-1)/67) ≠ 1 :=
      @power_ne_one 100374818273 3 ((100374818273-1)/67) [false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (3 : ZMod 100374818273)^((100374818273-1)/167) ≠ 1 :=
      @power_ne_one 100374818273 3 ((100374818273-1)/167) [false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h280339 : (3 : ZMod 100374818273)^((100374818273-1)/280339) ≠ 1 :=
      @power_ne_one 100374818273 3 ((100374818273-1)/280339) [false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime67,h67,prime167,h167,prime280339,h280339,True.intro⟩

theorem prime100378331929 : Nat.Prime 100378331929 := by
  apply prime_of_checked 100378331929 11 [2,2,2,3,3,7,199163357] (by decide +kernel)
  · exact @power_one 100378331929 11 (100378331929-1) [false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 100378331929)^((100378331929-1)/2) ≠ 1 :=
      @power_ne_one 100378331929 11 ((100378331929-1)/2) [false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 100378331929)^((100378331929-1)/3) ≠ 1 :=
      @power_ne_one 100378331929 11 ((100378331929-1)/3) [false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 100378331929)^((100378331929-1)/7) ≠ 1 :=
      @power_ne_one 100378331929 11 ((100378331929-1)/7) [false,false,false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199163357 : (11 : ZMod 100378331929)^((100378331929-1)/199163357) ≠ 1 :=
      @power_ne_one 100378331929 11 ((100378331929-1)/199163357) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime199163357,h199163357,True.intro⟩

theorem prime100380838979 : Nat.Prime 100380838979 := by
  apply prime_of_checked 100380838979 2 [2,7,17,73,947,6101] (by decide +kernel)
  · exact @power_one 100380838979 2 (100380838979-1) [false,true,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100380838979)^((100380838979-1)/2) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/2) [true,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 100380838979)^((100380838979-1)/7) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/7) [false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 100380838979)^((100380838979-1)/17) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/17) [false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 100380838979)^((100380838979-1)/73) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/73) [false,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h947 : (2 : ZMod 100380838979)^((100380838979-1)/947) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/947) [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6101 : (2 : ZMod 100380838979)^((100380838979-1)/6101) ≠ 1 :=
      @power_ne_one 100380838979 2 ((100380838979-1)/6101) [false,true,false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime17,h17,prime73,h73,prime947,h947,prime6101,h6101,True.intro⟩

theorem prime100380893099 : Nat.Prime 100380893099 := by
  apply prime_of_checked 100380893099 2 [2,50190446549] (by decide +kernel)
  · exact @power_one 100380893099 2 (100380893099-1) [false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100380893099)^((100380893099-1)/2) ≠ 1 :=
      @power_ne_one 100380893099 2 ((100380893099-1)/2) [true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h50190446549 : (2 : ZMod 100380893099)^((100380893099-1)/50190446549) ≠ 1 :=
      @power_ne_one 100380893099 2 ((100380893099-1)/50190446549) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime50190446549,h50190446549,True.intro⟩

theorem prime100388632327 : Nat.Prime 100388632327 := by
  apply prime_of_checked 100388632327 5 [2,3,1543,10843447] (by decide +kernel)
  · exact @power_one 100388632327 5 (100388632327-1) [false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100388632327)^((100388632327-1)/2) ≠ 1 :=
      @power_ne_one 100388632327 5 ((100388632327-1)/2) [true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100388632327)^((100388632327-1)/3) ≠ 1 :=
      @power_ne_one 100388632327 5 ((100388632327-1)/3) [false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1543 : (5 : ZMod 100388632327)^((100388632327-1)/1543) ≠ 1 :=
      @power_ne_one 100388632327 5 ((100388632327-1)/1543) [false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10843447 : (5 : ZMod 100388632327)^((100388632327-1)/10843447) ≠ 1 :=
      @power_ne_one 100388632327 5 ((100388632327-1)/10843447) [false,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1543,h1543,prime10843447,h10843447,True.intro⟩

theorem prime100389025171 : Nat.Prime 100389025171 := by
  apply prime_of_checked 100389025171 2 [2,3,3,5,7,163,977593] (by decide +kernel)
  · exact @power_one 100389025171 2 (100389025171-1) [false,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100389025171)^((100389025171-1)/2) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/2) [true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 100389025171)^((100389025171-1)/3) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/3) [false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 100389025171)^((100389025171-1)/5) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/5) [false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 100389025171)^((100389025171-1)/7) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/7) [false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 100389025171)^((100389025171-1)/163) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/163) [false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h977593 : (2 : ZMod 100389025171)^((100389025171-1)/977593) ≠ 1 :=
      @power_ne_one 100389025171 2 ((100389025171-1)/977593) [false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime163,h163,prime977593,h977593,True.intro⟩

theorem prime100389117923 : Nat.Prime 100389117923 := by
  apply prime_of_checked 100389117923 2 [2,1291,38880371] (by decide +kernel)
  · exact @power_one 100389117923 2 (100389117923-1) [false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100389117923)^((100389117923-1)/2) ≠ 1 :=
      @power_ne_one 100389117923 2 ((100389117923-1)/2) [true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1291 : (2 : ZMod 100389117923)^((100389117923-1)/1291) ≠ 1 :=
      @power_ne_one 100389117923 2 ((100389117923-1)/1291) [false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38880371 : (2 : ZMod 100389117923)^((100389117923-1)/38880371) ≠ 1 :=
      @power_ne_one 100389117923 2 ((100389117923-1)/38880371) [false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1291,h1291,prime38880371,h38880371,True.intro⟩

theorem prime100389146323 : Nat.Prime 100389146323 := by
  apply prime_of_checked 100389146323 2 [2,3,16731524387] (by decide +kernel)
  · exact @power_one 100389146323 2 (100389146323-1) [false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100389146323)^((100389146323-1)/2) ≠ 1 :=
      @power_ne_one 100389146323 2 ((100389146323-1)/2) [true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 100389146323)^((100389146323-1)/3) ≠ 1 :=
      @power_ne_one 100389146323 2 ((100389146323-1)/3) [false,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16731524387 : (2 : ZMod 100389146323)^((100389146323-1)/16731524387) ≠ 1 :=
      @power_ne_one 100389146323 2 ((100389146323-1)/16731524387) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime16731524387,h16731524387,True.intro⟩

theorem prime100389748633 : Nat.Prime 100389748633 := by
  apply prime_of_checked 100389748633 10 [2,2,2,3,24697,169369] (by decide +kernel)
  · exact @power_one 100389748633 10 (100389748633-1) [false,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 100389748633)^((100389748633-1)/2) ≠ 1 :=
      @power_ne_one 100389748633 10 ((100389748633-1)/2) [false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 100389748633)^((100389748633-1)/3) ≠ 1 :=
      @power_ne_one 100389748633 10 ((100389748633-1)/3) [false,false,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h24697 : (10 : ZMod 100389748633)^((100389748633-1)/24697) ≠ 1 :=
      @power_ne_one 100389748633 10 ((100389748633-1)/24697) [false,false,false,true,true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h169369 : (10 : ZMod 100389748633)^((100389748633-1)/169369) ≠ 1 :=
      @power_ne_one 100389748633 10 ((100389748633-1)/169369) [false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime24697,h24697,prime169369,h169369,True.intro⟩

theorem prime100390119593 : Nat.Prime 100390119593 := by
  apply prime_of_checked 100390119593 3 [2,2,2,7,43,41690249] (by decide +kernel)
  · exact @power_one 100390119593 3 (100390119593-1) [false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100390119593)^((100390119593-1)/2) ≠ 1 :=
      @power_ne_one 100390119593 3 ((100390119593-1)/2) [false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 100390119593)^((100390119593-1)/7) ≠ 1 :=
      @power_ne_one 100390119593 3 ((100390119593-1)/7) [false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 100390119593)^((100390119593-1)/43) ≠ 1 :=
      @power_ne_one 100390119593 3 ((100390119593-1)/43) [false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41690249 : (3 : ZMod 100390119593)^((100390119593-1)/41690249) ≠ 1 :=
      @power_ne_one 100390119593 3 ((100390119593-1)/41690249) [false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime43,h43,prime41690249,h41690249,True.intro⟩

theorem prime100392291121 : Nat.Prime 100392291121 := by
  apply prime_of_checked 100392291121 7 [2,2,2,2,3,5,11,347,109589] (by decide +kernel)
  · exact @power_one 100392291121 7 (100392291121-1) [false,false,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 100392291121)^((100392291121-1)/2) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/2) [false,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 100392291121)^((100392291121-1)/3) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/3) [false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 100392291121)^((100392291121-1)/5) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/5) [false,false,false,false,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 100392291121)^((100392291121-1)/11) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/11) [false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (7 : ZMod 100392291121)^((100392291121-1)/347) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/347) [false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109589 : (7 : ZMod 100392291121)^((100392291121-1)/109589) ≠ 1 :=
      @power_ne_one 100392291121 7 ((100392291121-1)/109589) [false,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime347,h347,prime109589,h109589,True.intro⟩

theorem prime100392291137 : Nat.Prime 100392291137 := by
  apply prime_of_checked 100392291137 3 [2,2,2,2,2,2,15859,98911] (by decide +kernel)
  · exact @power_one 100392291137 3 (100392291137-1) [false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100392291137)^((100392291137-1)/2) ≠ 1 :=
      @power_ne_one 100392291137 3 ((100392291137-1)/2) [false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15859 : (3 : ZMod 100392291137)^((100392291137-1)/15859) ≠ 1 :=
      @power_ne_one 100392291137 3 ((100392291137-1)/15859) [false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h98911 : (3 : ZMod 100392291137)^((100392291137-1)/98911) ≠ 1 :=
      @power_ne_one 100392291137 3 ((100392291137-1)/98911) [false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime15859,h15859,prime98911,h98911,True.intro⟩

theorem prime100392299017 : Nat.Prime 100392299017 := by
  apply prime_of_checked 100392299017 7 [2,2,2,3,4183012459] (by decide +kernel)
  · exact @power_one 100392299017 7 (100392299017-1) [false,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 100392299017)^((100392299017-1)/2) ≠ 1 :=
      @power_ne_one 100392299017 7 ((100392299017-1)/2) [false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 100392299017)^((100392299017-1)/3) ≠ 1 :=
      @power_ne_one 100392299017 7 ((100392299017-1)/3) [false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4183012459 : (7 : ZMod 100392299017)^((100392299017-1)/4183012459) ≠ 1 :=
      @power_ne_one 100392299017 7 ((100392299017-1)/4183012459) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime4183012459,h4183012459,True.intro⟩

theorem prime100394105243 : Nat.Prime 100394105243 := by
  apply prime_of_checked 100394105243 2 [2,29,101,1861,9209] (by decide +kernel)
  · exact @power_one 100394105243 2 (100394105243-1) [false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100394105243)^((100394105243-1)/2) ≠ 1 :=
      @power_ne_one 100394105243 2 ((100394105243-1)/2) [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 100394105243)^((100394105243-1)/29) ≠ 1 :=
      @power_ne_one 100394105243 2 ((100394105243-1)/29) [false,true,false,false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 100394105243)^((100394105243-1)/101) ≠ 1 :=
      @power_ne_one 100394105243 2 ((100394105243-1)/101) [false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1861 : (2 : ZMod 100394105243)^((100394105243-1)/1861) ≠ 1 :=
      @power_ne_one 100394105243 2 ((100394105243-1)/1861) [false,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9209 : (2 : ZMod 100394105243)^((100394105243-1)/9209) ≠ 1 :=
      @power_ne_one 100394105243 2 ((100394105243-1)/9209) [false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime101,h101,prime1861,h1861,prime9209,h9209,True.intro⟩

theorem prime100394105267 : Nat.Prime 100394105267 := by
  apply prime_of_checked 100394105267 2 [2,7,13,551615963] (by decide +kernel)
  · exact @power_one 100394105267 2 (100394105267-1) [false,true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100394105267)^((100394105267-1)/2) ≠ 1 :=
      @power_ne_one 100394105267 2 ((100394105267-1)/2) [true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 100394105267)^((100394105267-1)/7) ≠ 1 :=
      @power_ne_one 100394105267 2 ((100394105267-1)/7) [false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 100394105267)^((100394105267-1)/13) ≠ 1 :=
      @power_ne_one 100394105267 2 ((100394105267-1)/13) [false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h551615963 : (2 : ZMod 100394105267)^((100394105267-1)/551615963) ≠ 1 :=
      @power_ne_one 100394105267 2 ((100394105267-1)/551615963) [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime13,h13,prime551615963,h551615963,True.intro⟩

theorem prime100394476211 : Nat.Prime 100394476211 := by
  apply prime_of_checked 100394476211 2 [2,5,7,29,1637,30211] (by decide +kernel)
  · exact @power_one 100394476211 2 (100394476211-1) [false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100394476211)^((100394476211-1)/2) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/2) [true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 100394476211)^((100394476211-1)/5) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/5) [false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 100394476211)^((100394476211-1)/7) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/7) [false,true,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 100394476211)^((100394476211-1)/29) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/29) [false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1637 : (2 : ZMod 100394476211)^((100394476211-1)/1637) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/1637) [false,true,false,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h30211 : (2 : ZMod 100394476211)^((100394476211-1)/30211) ≠ 1 :=
      @power_ne_one 100394476211 2 ((100394476211-1)/30211) [false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime29,h29,prime1637,h1637,prime30211,h30211,True.intro⟩

theorem prime100394849299 : Nat.Prime 100394849299 := by
  apply prime_of_checked 100394849299 3 [2,3,16732474883] (by decide +kernel)
  · exact @power_one 100394849299 3 (100394849299-1) [false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100394849299)^((100394849299-1)/2) ≠ 1 :=
      @power_ne_one 100394849299 3 ((100394849299-1)/2) [true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100394849299)^((100394849299-1)/3) ≠ 1 :=
      @power_ne_one 100394849299 3 ((100394849299-1)/3) [false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16732474883 : (3 : ZMod 100394849299)^((100394849299-1)/16732474883) ≠ 1 :=
      @power_ne_one 100394849299 3 ((100394849299-1)/16732474883) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime16732474883,h16732474883,True.intro⟩

theorem prime100394991139 : Nat.Prime 100394991139 := by
  apply prime_of_checked 100394991139 10 [2,3,13,13,17,19,306529] (by decide +kernel)
  · exact @power_one 100394991139 10 (100394991139-1) [false,true,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 100394991139)^((100394991139-1)/2) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/2) [true,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 100394991139)^((100394991139-1)/3) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/3) [false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 100394991139)^((100394991139-1)/13) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/13) [false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 100394991139)^((100394991139-1)/17) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/17) [false,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 100394991139)^((100394991139-1)/19) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/19) [false,true,true,false,true,false,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h306529 : (10 : ZMod 100394991139)^((100394991139-1)/306529) ≠ 1 :=
      @power_ne_one 100394991139 10 ((100394991139-1)/306529) [false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime13,h13,prime17,h17,prime19,h19,prime306529,h306529,True.intro⟩

theorem prime100395288647 : Nat.Prime 100395288647 := by
  apply prime_of_checked 100395288647 5 [2,109,229,719,2797] (by decide +kernel)
  · exact @power_one 100395288647 5 (100395288647-1) [false,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100395288647)^((100395288647-1)/2) ≠ 1 :=
      @power_ne_one 100395288647 5 ((100395288647-1)/2) [true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 100395288647)^((100395288647-1)/109) ≠ 1 :=
      @power_ne_one 100395288647 5 ((100395288647-1)/109) [false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (5 : ZMod 100395288647)^((100395288647-1)/229) ≠ 1 :=
      @power_ne_one 100395288647 5 ((100395288647-1)/229) [false,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h719 : (5 : ZMod 100395288647)^((100395288647-1)/719) ≠ 1 :=
      @power_ne_one 100395288647 5 ((100395288647-1)/719) [false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2797 : (5 : ZMod 100395288647)^((100395288647-1)/2797) ≠ 1 :=
      @power_ne_one 100395288647 5 ((100395288647-1)/2797) [false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime109,h109,prime229,h229,prime719,h719,prime2797,h2797,True.intro⟩

theorem prime100395308227 : Nat.Prime 100395308227 := by
  apply prime_of_checked 100395308227 5 [2,3,127,191,689803] (by decide +kernel)
  · exact @power_one 100395308227 5 (100395308227-1) [false,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100395308227)^((100395308227-1)/2) ≠ 1 :=
      @power_ne_one 100395308227 5 ((100395308227-1)/2) [true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100395308227)^((100395308227-1)/3) ≠ 1 :=
      @power_ne_one 100395308227 5 ((100395308227-1)/3) [false,true,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (5 : ZMod 100395308227)^((100395308227-1)/127) ≠ 1 :=
      @power_ne_one 100395308227 5 ((100395308227-1)/127) [false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (5 : ZMod 100395308227)^((100395308227-1)/191) ≠ 1 :=
      @power_ne_one 100395308227 5 ((100395308227-1)/191) [false,true,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h689803 : (5 : ZMod 100395308227)^((100395308227-1)/689803) ≠ 1 :=
      @power_ne_one 100395308227 5 ((100395308227-1)/689803) [false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime127,h127,prime191,h191,prime689803,h689803,True.intro⟩

theorem prime100395330127 : Nat.Prime 100395330127 := by
  apply prime_of_checked 100395330127 5 [2,3,7,13,183874231] (by decide +kernel)
  · exact @power_one 100395330127 5 (100395330127-1) [false,true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100395330127)^((100395330127-1)/2) ≠ 1 :=
      @power_ne_one 100395330127 5 ((100395330127-1)/2) [true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100395330127)^((100395330127-1)/3) ≠ 1 :=
      @power_ne_one 100395330127 5 ((100395330127-1)/3) [false,true,false,true,true,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 100395330127)^((100395330127-1)/7) ≠ 1 :=
      @power_ne_one 100395330127 5 ((100395330127-1)/7) [false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 100395330127)^((100395330127-1)/13) ≠ 1 :=
      @power_ne_one 100395330127 5 ((100395330127-1)/13) [false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h183874231 : (5 : ZMod 100395330127)^((100395330127-1)/183874231) ≠ 1 :=
      @power_ne_one 100395330127 5 ((100395330127-1)/183874231) [false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime13,h13,prime183874231,h183874231,True.intro⟩

theorem prime100395449923 : Nat.Prime 100395449923 := by
  apply prime_of_checked 100395449923 5 [2,3,83,83,2428883] (by decide +kernel)
  · exact @power_one 100395449923 5 (100395449923-1) [false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100395449923)^((100395449923-1)/2) ≠ 1 :=
      @power_ne_one 100395449923 5 ((100395449923-1)/2) [true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100395449923)^((100395449923-1)/3) ≠ 1 :=
      @power_ne_one 100395449923 5 ((100395449923-1)/3) [false,true,true,false,true,false,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 100395449923)^((100395449923-1)/83) ≠ 1 :=
      @power_ne_one 100395449923 5 ((100395449923-1)/83) [false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2428883 : (5 : ZMod 100395449923)^((100395449923-1)/2428883) ≠ 1 :=
      @power_ne_one 100395449923 5 ((100395449923-1)/2428883) [false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime83,h83,prime83,h83,prime2428883,h2428883,True.intro⟩

theorem prime100395451159 : Nat.Prime 100395451159 := by
  apply prime_of_checked 100395451159 3 [2,3,17,419,2349091] (by decide +kernel)
  · exact @power_one 100395451159 3 (100395451159-1) [false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395451159)^((100395451159-1)/2) ≠ 1 :=
      @power_ne_one 100395451159 3 ((100395451159-1)/2) [true,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100395451159)^((100395451159-1)/3) ≠ 1 :=
      @power_ne_one 100395451159 3 ((100395451159-1)/3) [false,true,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 100395451159)^((100395451159-1)/17) ≠ 1 :=
      @power_ne_one 100395451159 3 ((100395451159-1)/17) [false,true,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h419 : (3 : ZMod 100395451159)^((100395451159-1)/419) ≠ 1 :=
      @power_ne_one 100395451159 3 ((100395451159-1)/419) [false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2349091 : (3 : ZMod 100395451159)^((100395451159-1)/2349091) ≠ 1 :=
      @power_ne_one 100395451159 3 ((100395451159-1)/2349091) [false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime419,h419,prime2349091,h2349091,True.intro⟩

theorem prime100395451523 : Nat.Prime 100395451523 := by
  apply prime_of_checked 100395451523 2 [2,401,563,222347] (by decide +kernel)
  · exact @power_one 100395451523 2 (100395451523-1) [false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395451523)^((100395451523-1)/2) ≠ 1 :=
      @power_ne_one 100395451523 2 ((100395451523-1)/2) [true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h401 : (2 : ZMod 100395451523)^((100395451523-1)/401) ≠ 1 :=
      @power_ne_one 100395451523 2 ((100395451523-1)/401) [false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h563 : (2 : ZMod 100395451523)^((100395451523-1)/563) ≠ 1 :=
      @power_ne_one 100395451523 2 ((100395451523-1)/563) [false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h222347 : (2 : ZMod 100395451523)^((100395451523-1)/222347) ≠ 1 :=
      @power_ne_one 100395451523 2 ((100395451523-1)/222347) [false,true,true,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime401,h401,prime563,h563,prime222347,h222347,True.intro⟩

theorem prime100395451531 : Nat.Prime 100395451531 := by
  apply prime_of_checked 100395451531 19 [2,3,3,5,11,101409547] (by decide +kernel)
  · exact @power_one 100395451531 19 (100395451531-1) [false,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 100395451531)^((100395451531-1)/2) ≠ 1 :=
      @power_ne_one 100395451531 19 ((100395451531-1)/2) [true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 100395451531)^((100395451531-1)/3) ≠ 1 :=
      @power_ne_one 100395451531 19 ((100395451531-1)/3) [false,true,true,true,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 100395451531)^((100395451531-1)/5) ≠ 1 :=
      @power_ne_one 100395451531 19 ((100395451531-1)/5) [false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (19 : ZMod 100395451531)^((100395451531-1)/11) ≠ 1 :=
      @power_ne_one 100395451531 19 ((100395451531-1)/11) [false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101409547 : (19 : ZMod 100395451531)^((100395451531-1)/101409547) ≠ 1 :=
      @power_ne_one 100395451531 19 ((100395451531-1)/101409547) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime11,h11,prime101409547,h101409547,True.intro⟩

theorem prime100395627217 : Nat.Prime 100395627217 := by
  apply prime_of_checked 100395627217 5 [2,2,2,2,3,2091575567] (by decide +kernel)
  · exact @power_one 100395627217 5 (100395627217-1) [false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 100395627217)^((100395627217-1)/2) ≠ 1 :=
      @power_ne_one 100395627217 5 ((100395627217-1)/2) [false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 100395627217)^((100395627217-1)/3) ≠ 1 :=
      @power_ne_one 100395627217 5 ((100395627217-1)/3) [false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2091575567 : (5 : ZMod 100395627217)^((100395627217-1)/2091575567) ≠ 1 :=
      @power_ne_one 100395627217 5 ((100395627217-1)/2091575567) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2091575567,h2091575567,True.intro⟩

theorem prime100395681499 : Nat.Prime 100395681499 := by
  apply prime_of_checked 100395681499 2 [2,3,3,3,3,7,3583,24709] (by decide +kernel)
  · exact @power_one 100395681499 2 (100395681499-1) [false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395681499)^((100395681499-1)/2) ≠ 1 :=
      @power_ne_one 100395681499 2 ((100395681499-1)/2) [true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 100395681499)^((100395681499-1)/3) ≠ 1 :=
      @power_ne_one 100395681499 2 ((100395681499-1)/3) [false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 100395681499)^((100395681499-1)/7) ≠ 1 :=
      @power_ne_one 100395681499 2 ((100395681499-1)/7) [false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3583 : (2 : ZMod 100395681499)^((100395681499-1)/3583) ≠ 1 :=
      @power_ne_one 100395681499 2 ((100395681499-1)/3583) [false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h24709 : (2 : ZMod 100395681499)^((100395681499-1)/24709) ≠ 1 :=
      @power_ne_one 100395681499 2 ((100395681499-1)/24709) [false,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime3583,h3583,prime24709,h24709,True.intro⟩

theorem prime100395701071 : Nat.Prime 100395701071 := by
  apply prime_of_checked 100395701071 6 [2,3,5,7,3571,133877] (by decide +kernel)
  · exact @power_one 100395701071 6 (100395701071-1) [false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 100395701071)^((100395701071-1)/2) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/2) [true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 100395701071)^((100395701071-1)/3) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/3) [false,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 100395701071)^((100395701071-1)/5) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/5) [false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 100395701071)^((100395701071-1)/7) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/7) [false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3571 : (6 : ZMod 100395701071)^((100395701071-1)/3571) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/3571) [false,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h133877 : (6 : ZMod 100395701071)^((100395701071-1)/133877) ≠ 1 :=
      @power_ne_one 100395701071 6 ((100395701071-1)/133877) [false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime3571,h3571,prime133877,h133877,True.intro⟩

theorem prime100395702179 : Nat.Prime 100395702179 := by
  apply prime_of_checked 100395702179 2 [2,31,23833,67943] (by decide +kernel)
  · exact @power_one 100395702179 2 (100395702179-1) [false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395702179)^((100395702179-1)/2) ≠ 1 :=
      @power_ne_one 100395702179 2 ((100395702179-1)/2) [true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 100395702179)^((100395702179-1)/31) ≠ 1 :=
      @power_ne_one 100395702179 2 ((100395702179-1)/31) [false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23833 : (2 : ZMod 100395702179)^((100395702179-1)/23833) ≠ 1 :=
      @power_ne_one 100395702179 2 ((100395702179-1)/23833) [false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67943 : (2 : ZMod 100395702179)^((100395702179-1)/67943) ≠ 1 :=
      @power_ne_one 100395702179 2 ((100395702179-1)/67943) [false,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime23833,h23833,prime67943,h67943,True.intro⟩

theorem prime100395722963 : Nat.Prime 100395722963 := by
  apply prime_of_checked 100395722963 2 [2,50197861481] (by decide +kernel)
  · exact @power_one 100395722963 2 (100395722963-1) [false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395722963)^((100395722963-1)/2) ≠ 1 :=
      @power_ne_one 100395722963 2 ((100395722963-1)/2) [true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h50197861481 : (2 : ZMod 100395722963)^((100395722963-1)/50197861481) ≠ 1 :=
      @power_ne_one 100395722963 2 ((100395722963-1)/50197861481) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime50197861481,h50197861481,True.intro⟩

theorem prime100395758401 : Nat.Prime 100395758401 := by
  apply prime_of_checked 100395758401 23 [2,2,2,2,2,2,3,5,5,7,2987969] (by decide +kernel)
  · exact @power_one 100395758401 23 (100395758401-1) [false,false,false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 100395758401)^((100395758401-1)/2) ≠ 1 :=
      @power_ne_one 100395758401 23 ((100395758401-1)/2) [false,false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (23 : ZMod 100395758401)^((100395758401-1)/3) ≠ 1 :=
      @power_ne_one 100395758401 23 ((100395758401-1)/3) [false,false,false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 100395758401)^((100395758401-1)/5) ≠ 1 :=
      @power_ne_one 100395758401 23 ((100395758401-1)/5) [false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (23 : ZMod 100395758401)^((100395758401-1)/7) ≠ 1 :=
      @power_ne_one 100395758401 23 ((100395758401-1)/7) [false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2987969 : (23 : ZMod 100395758401)^((100395758401-1)/2987969) ≠ 1 :=
      @power_ne_one 100395758401 23 ((100395758401-1)/2987969) [false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,prime2987969,h2987969,True.intro⟩

theorem prime100395769289 : Nat.Prime 100395769289 := by
  apply prime_of_checked 100395769289 3 [2,2,2,27259,460379] (by decide +kernel)
  · exact @power_one 100395769289 3 (100395769289-1) [false,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395769289)^((100395769289-1)/2) ≠ 1 :=
      @power_ne_one 100395769289 3 ((100395769289-1)/2) [false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h27259 : (3 : ZMod 100395769289)^((100395769289-1)/27259) ≠ 1 :=
      @power_ne_one 100395769289 3 ((100395769289-1)/27259) [false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h460379 : (3 : ZMod 100395769289)^((100395769289-1)/460379) ≠ 1 :=
      @power_ne_one 100395769289 3 ((100395769289-1)/460379) [false,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime27259,h27259,prime460379,h460379,True.intro⟩

theorem prime100395769339 : Nat.Prime 100395769339 := by
  apply prime_of_checked 100395769339 10 [2,3,3,593,743,12659] (by decide +kernel)
  · exact @power_one 100395769339 10 (100395769339-1) [false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 100395769339)^((100395769339-1)/2) ≠ 1 :=
      @power_ne_one 100395769339 10 ((100395769339-1)/2) [true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 100395769339)^((100395769339-1)/3) ≠ 1 :=
      @power_ne_one 100395769339 10 ((100395769339-1)/3) [false,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h593 : (10 : ZMod 100395769339)^((100395769339-1)/593) ≠ 1 :=
      @power_ne_one 100395769339 10 ((100395769339-1)/593) [false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h743 : (10 : ZMod 100395769339)^((100395769339-1)/743) ≠ 1 :=
      @power_ne_one 100395769339 10 ((100395769339-1)/743) [false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12659 : (10 : ZMod 100395769339)^((100395769339-1)/12659) ≠ 1 :=
      @power_ne_one 100395769339 10 ((100395769339-1)/12659) [false,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime593,h593,prime743,h743,prime12659,h12659,True.intro⟩

end A154258.ThreePrime316853
