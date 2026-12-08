import Mathlib
import ThreePrime428339C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime3119 : Nat.Prime 3119 := by
  apply prime_of_checked 3119 7 [2,1559] (by decide +kernel)
  · exact @power_one 3119 7 (3119-1) [false,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3119)^((3119-1)/2) ≠ 1 :=
      @power_ne_one 3119 7 ((3119-1)/2) [true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1559 : (7 : ZMod 3119)^((3119-1)/1559) ≠ 1 :=
      @power_ne_one 3119 7 ((3119-1)/1559) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1559,h1559,True.intro⟩

theorem prime3203 : Nat.Prime 3203 := by
  apply prime_of_checked 3203 2 [2,1601] (by decide +kernel)
  · exact @power_one 3203 2 (3203-1) [false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3203)^((3203-1)/2) ≠ 1 :=
      @power_ne_one 3203 2 ((3203-1)/2) [true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1601 : (2 : ZMod 3203)^((3203-1)/1601) ≠ 1 :=
      @power_ne_one 3203 2 ((3203-1)/1601) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1601,h1601,True.intro⟩

theorem prime3217 : Nat.Prime 3217 := by
  apply prime_of_checked 3217 5 [2,2,2,2,3,67] (by decide +kernel)
  · exact @power_one 3217 5 (3217-1) [false,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3217)^((3217-1)/2) ≠ 1 :=
      @power_ne_one 3217 5 ((3217-1)/2) [false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3217)^((3217-1)/3) ≠ 1 :=
      @power_ne_one 3217 5 ((3217-1)/3) [false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 3217)^((3217-1)/67) ≠ 1 :=
      @power_ne_one 3217 5 ((3217-1)/67) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime67,h67,True.intro⟩

theorem prime3221 : Nat.Prime 3221 := by
  apply prime_of_checked 3221 10 [2,2,5,7,23] (by decide +kernel)
  · exact @power_one 3221 10 (3221-1) [false,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 3221)^((3221-1)/2) ≠ 1 :=
      @power_ne_one 3221 10 ((3221-1)/2) [false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 3221)^((3221-1)/5) ≠ 1 :=
      @power_ne_one 3221 10 ((3221-1)/5) [false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 3221)^((3221-1)/7) ≠ 1 :=
      @power_ne_one 3221 10 ((3221-1)/7) [false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 3221)^((3221-1)/23) ≠ 1 :=
      @power_ne_one 3221 10 ((3221-1)/23) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime23,h23,True.intro⟩

theorem prime3347 : Nat.Prime 3347 := by
  apply prime_of_checked 3347 2 [2,7,239] (by decide +kernel)
  · exact @power_one 3347 2 (3347-1) [false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3347)^((3347-1)/2) ≠ 1 :=
      @power_ne_one 3347 2 ((3347-1)/2) [true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3347)^((3347-1)/7) ≠ 1 :=
      @power_ne_one 3347 2 ((3347-1)/7) [false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 3347)^((3347-1)/239) ≠ 1 :=
      @power_ne_one 3347 2 ((3347-1)/239) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime239,h239,True.intro⟩

theorem prime3449 : Nat.Prime 3449 := by
  apply prime_of_checked 3449 3 [2,2,2,431] (by decide +kernel)
  · exact @power_one 3449 3 (3449-1) [false,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3449)^((3449-1)/2) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/2) [false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (3 : ZMod 3449)^((3449-1)/431) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/431) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime431,h431,True.intro⟩

theorem prime3461 : Nat.Prime 3461 := by
  apply prime_of_checked 3461 2 [2,2,5,173] (by decide +kernel)
  · exact @power_one 3461 2 (3461-1) [false,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3461)^((3461-1)/2) ≠ 1 :=
      @power_ne_one 3461 2 ((3461-1)/2) [false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3461)^((3461-1)/5) ≠ 1 :=
      @power_ne_one 3461 2 ((3461-1)/5) [false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 3461)^((3461-1)/173) ≠ 1 :=
      @power_ne_one 3461 2 ((3461-1)/173) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime173,h173,True.intro⟩

theorem prime3463 : Nat.Prime 3463 := by
  apply prime_of_checked 3463 3 [2,3,577] (by decide +kernel)
  · exact @power_one 3463 3 (3463-1) [false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3463)^((3463-1)/2) ≠ 1 :=
      @power_ne_one 3463 3 ((3463-1)/2) [true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3463)^((3463-1)/3) ≠ 1 :=
      @power_ne_one 3463 3 ((3463-1)/3) [false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h577 : (3 : ZMod 3463)^((3463-1)/577) ≠ 1 :=
      @power_ne_one 3463 3 ((3463-1)/577) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime577,h577,True.intro⟩

theorem prime3613 : Nat.Prime 3613 := by
  apply prime_of_checked 3613 2 [2,2,3,7,43] (by decide +kernel)
  · exact @power_one 3613 2 (3613-1) [false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3613)^((3613-1)/2) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/2) [false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3613)^((3613-1)/3) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/3) [false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3613)^((3613-1)/7) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/7) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 3613)^((3613-1)/43) ≠ 1 :=
      @power_ne_one 3613 2 ((3613-1)/43) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime43,h43,True.intro⟩

theorem prime4099 : Nat.Prime 4099 := by
  apply prime_of_checked 4099 2 [2,3,683] (by decide +kernel)
  · exact @power_one 4099 2 (4099-1) [false,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4099)^((4099-1)/2) ≠ 1 :=
      @power_ne_one 4099 2 ((4099-1)/2) [true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4099)^((4099-1)/3) ≠ 1 :=
      @power_ne_one 4099 2 ((4099-1)/3) [false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h683 : (2 : ZMod 4099)^((4099-1)/683) ≠ 1 :=
      @power_ne_one 4099 2 ((4099-1)/683) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime683,h683,True.intro⟩

theorem prime4159 : Nat.Prime 4159 := by
  apply prime_of_checked 4159 3 [2,3,3,3,7,11] (by decide +kernel)
  · exact @power_one 4159 3 (4159-1) [false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4159)^((4159-1)/2) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/2) [true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4159)^((4159-1)/3) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/3) [false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4159)^((4159-1)/7) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/7) [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 4159)^((4159-1)/11) ≠ 1 :=
      @power_ne_one 4159 3 ((4159-1)/11) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime11,h11,True.intro⟩

theorem prime4363 : Nat.Prime 4363 := by
  apply prime_of_checked 4363 2 [2,3,727] (by decide +kernel)
  · exact @power_one 4363 2 (4363-1) [false,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4363)^((4363-1)/2) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/2) [true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4363)^((4363-1)/3) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/3) [false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h727 : (2 : ZMod 4363)^((4363-1)/727) ≠ 1 :=
      @power_ne_one 4363 2 ((4363-1)/727) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime727,h727,True.intro⟩

theorem prime5039 : Nat.Prime 5039 := by
  apply prime_of_checked 5039 11 [2,11,229] (by decide +kernel)
  · exact @power_one 5039 11 (5039-1) [false,true,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5039)^((5039-1)/2) ≠ 1 :=
      @power_ne_one 5039 11 ((5039-1)/2) [true,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 5039)^((5039-1)/11) ≠ 1 :=
      @power_ne_one 5039 11 ((5039-1)/11) [false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (11 : ZMod 5039)^((5039-1)/229) ≠ 1 :=
      @power_ne_one 5039 11 ((5039-1)/229) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime229,h229,True.intro⟩

theorem prime5087 : Nat.Prime 5087 := by
  apply prime_of_checked 5087 5 [2,2543] (by decide +kernel)
  · exact @power_one 5087 5 (5087-1) [false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5087)^((5087-1)/2) ≠ 1 :=
      @power_ne_one 5087 5 ((5087-1)/2) [true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2543 : (5 : ZMod 5087)^((5087-1)/2543) ≠ 1 :=
      @power_ne_one 5087 5 ((5087-1)/2543) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2543,h2543,True.intro⟩

theorem prime5113 : Nat.Prime 5113 := by
  apply prime_of_checked 5113 19 [2,2,2,3,3,71] (by decide +kernel)
  · exact @power_one 5113 19 (5113-1) [false,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 5113)^((5113-1)/2) ≠ 1 :=
      @power_ne_one 5113 19 ((5113-1)/2) [false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 5113)^((5113-1)/3) ≠ 1 :=
      @power_ne_one 5113 19 ((5113-1)/3) [false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (19 : ZMod 5113)^((5113-1)/71) ≠ 1 :=
      @power_ne_one 5113 19 ((5113-1)/71) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime71,h71,True.intro⟩

theorem prime5153 : Nat.Prime 5153 := by
  apply prime_of_checked 5153 5 [2,2,2,2,2,7,23] (by decide +kernel)
  · exact @power_one 5153 5 (5153-1) [false,false,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5153)^((5153-1)/2) ≠ 1 :=
      @power_ne_one 5153 5 ((5153-1)/2) [false,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 5153)^((5153-1)/7) ≠ 1 :=
      @power_ne_one 5153 5 ((5153-1)/7) [false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 5153)^((5153-1)/23) ≠ 1 :=
      @power_ne_one 5153 5 ((5153-1)/23) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime23,h23,True.intro⟩

theorem prime5839 : Nat.Prime 5839 := by
  apply prime_of_checked 5839 6 [2,3,7,139] (by decide +kernel)
  · exact @power_one 5839 6 (5839-1) [false,true,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5839)^((5839-1)/2) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/2) [true,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5839)^((5839-1)/3) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/3) [false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 5839)^((5839-1)/7) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/7) [false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (6 : ZMod 5839)^((5839-1)/139) ≠ 1 :=
      @power_ne_one 5839 6 ((5839-1)/139) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime139,h139,True.intro⟩

theorem prime6079 : Nat.Prime 6079 := by
  apply prime_of_checked 6079 17 [2,3,1013] (by decide +kernel)
  · exact @power_one 6079 17 (6079-1) [false,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 6079)^((6079-1)/2) ≠ 1 :=
      @power_ne_one 6079 17 ((6079-1)/2) [true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 6079)^((6079-1)/3) ≠ 1 :=
      @power_ne_one 6079 17 ((6079-1)/3) [false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1013 : (17 : ZMod 6079)^((6079-1)/1013) ≠ 1 :=
      @power_ne_one 6079 17 ((6079-1)/1013) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1013,h1013,True.intro⟩

theorem prime6257 : Nat.Prime 6257 := by
  apply prime_of_checked 6257 3 [2,2,2,2,17,23] (by decide +kernel)
  · exact @power_one 6257 3 (6257-1) [false,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6257)^((6257-1)/2) ≠ 1 :=
      @power_ne_one 6257 3 ((6257-1)/2) [false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 6257)^((6257-1)/17) ≠ 1 :=
      @power_ne_one 6257 3 ((6257-1)/17) [false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 6257)^((6257-1)/23) ≠ 1 :=
      @power_ne_one 6257 3 ((6257-1)/23) [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime23,h23,True.intro⟩

theorem prime6343 : Nat.Prime 6343 := by
  apply prime_of_checked 6343 3 [2,3,7,151] (by decide +kernel)
  · exact @power_one 6343 3 (6343-1) [false,true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6343)^((6343-1)/2) ≠ 1 :=
      @power_ne_one 6343 3 ((6343-1)/2) [true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 6343)^((6343-1)/3) ≠ 1 :=
      @power_ne_one 6343 3 ((6343-1)/3) [false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 6343)^((6343-1)/7) ≠ 1 :=
      @power_ne_one 6343 3 ((6343-1)/7) [false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 6343)^((6343-1)/151) ≠ 1 :=
      @power_ne_one 6343 3 ((6343-1)/151) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime151,h151,True.intro⟩

theorem prime6379 : Nat.Prime 6379 := by
  apply prime_of_checked 6379 2 [2,3,1063] (by decide +kernel)
  · exact @power_one 6379 2 (6379-1) [false,true,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6379)^((6379-1)/2) ≠ 1 :=
      @power_ne_one 6379 2 ((6379-1)/2) [true,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6379)^((6379-1)/3) ≠ 1 :=
      @power_ne_one 6379 2 ((6379-1)/3) [false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1063 : (2 : ZMod 6379)^((6379-1)/1063) ≠ 1 :=
      @power_ne_one 6379 2 ((6379-1)/1063) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1063,h1063,True.intro⟩

theorem prime6449 : Nat.Prime 6449 := by
  apply prime_of_checked 6449 3 [2,2,2,2,13,31] (by decide +kernel)
  · exact @power_one 6449 3 (6449-1) [false,false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6449)^((6449-1)/2) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/2) [false,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 6449)^((6449-1)/13) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/13) [false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 6449)^((6449-1)/31) ≠ 1 :=
      @power_ne_one 6449 3 ((6449-1)/31) [false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime31,h31,True.intro⟩

theorem prime6521 : Nat.Prime 6521 := by
  apply prime_of_checked 6521 6 [2,2,2,5,163] (by decide +kernel)
  · exact @power_one 6521 6 (6521-1) [false,false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 6521)^((6521-1)/2) ≠ 1 :=
      @power_ne_one 6521 6 ((6521-1)/2) [false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 6521)^((6521-1)/5) ≠ 1 :=
      @power_ne_one 6521 6 ((6521-1)/5) [false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (6 : ZMod 6521)^((6521-1)/163) ≠ 1 :=
      @power_ne_one 6521 6 ((6521-1)/163) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime163,h163,True.intro⟩

theorem prime6547 : Nat.Prime 6547 := by
  apply prime_of_checked 6547 2 [2,3,1091] (by decide +kernel)
  · exact @power_one 6547 2 (6547-1) [false,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6547)^((6547-1)/2) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/2) [true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6547)^((6547-1)/3) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1091 : (2 : ZMod 6547)^((6547-1)/1091) ≠ 1 :=
      @power_ne_one 6547 2 ((6547-1)/1091) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1091,h1091,True.intro⟩

theorem prime6857 : Nat.Prime 6857 := by
  apply prime_of_checked 6857 3 [2,2,2,857] (by decide +kernel)
  · exact @power_one 6857 3 (6857-1) [false,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6857)^((6857-1)/2) ≠ 1 :=
      @power_ne_one 6857 3 ((6857-1)/2) [false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h857 : (3 : ZMod 6857)^((6857-1)/857) ≠ 1 :=
      @power_ne_one 6857 3 ((6857-1)/857) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime857,h857,True.intro⟩

theorem prime7253 : Nat.Prime 7253 := by
  apply prime_of_checked 7253 2 [2,2,7,7,37] (by decide +kernel)
  · exact @power_one 7253 2 (7253-1) [false,false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7253)^((7253-1)/2) ≠ 1 :=
      @power_ne_one 7253 2 ((7253-1)/2) [false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7253)^((7253-1)/7) ≠ 1 :=
      @power_ne_one 7253 2 ((7253-1)/7) [false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 7253)^((7253-1)/37) ≠ 1 :=
      @power_ne_one 7253 2 ((7253-1)/37) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,prime37,h37,True.intro⟩

theorem prime7459 : Nat.Prime 7459 := by
  apply prime_of_checked 7459 2 [2,3,11,113] (by decide +kernel)
  · exact @power_one 7459 2 (7459-1) [false,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7459)^((7459-1)/2) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/2) [true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7459)^((7459-1)/3) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/3) [false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 7459)^((7459-1)/11) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/11) [false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 7459)^((7459-1)/113) ≠ 1 :=
      @power_ne_one 7459 2 ((7459-1)/113) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime113,h113,True.intro⟩

theorem prime8209 : Nat.Prime 8209 := by
  apply prime_of_checked 8209 7 [2,2,2,2,3,3,3,19] (by decide +kernel)
  · exact @power_one 8209 7 (8209-1) [false,false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 8209)^((8209-1)/2) ≠ 1 :=
      @power_ne_one 8209 7 ((8209-1)/2) [false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 8209)^((8209-1)/3) ≠ 1 :=
      @power_ne_one 8209 7 ((8209-1)/3) [false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 8209)^((8209-1)/19) ≠ 1 :=
      @power_ne_one 8209 7 ((8209-1)/19) [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime19,h19,True.intro⟩

theorem prime8609 : Nat.Prime 8609 := by
  apply prime_of_checked 8609 3 [2,2,2,2,2,269] (by decide +kernel)
  · exact @power_one 8609 3 (8609-1) [false,false,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8609)^((8609-1)/2) ≠ 1 :=
      @power_ne_one 8609 3 ((8609-1)/2) [false,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (3 : ZMod 8609)^((8609-1)/269) ≠ 1 :=
      @power_ne_one 8609 3 ((8609-1)/269) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime269,h269,True.intro⟩

theorem prime8839 : Nat.Prime 8839 := by
  apply prime_of_checked 8839 3 [2,3,3,491] (by decide +kernel)
  · exact @power_one 8839 3 (8839-1) [false,true,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8839)^((8839-1)/2) ≠ 1 :=
      @power_ne_one 8839 3 ((8839-1)/2) [true,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8839)^((8839-1)/3) ≠ 1 :=
      @power_ne_one 8839 3 ((8839-1)/3) [false,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (3 : ZMod 8839)^((8839-1)/491) ≠ 1 :=
      @power_ne_one 8839 3 ((8839-1)/491) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime491,h491,True.intro⟩

theorem prime9013 : Nat.Prime 9013 := by
  apply prime_of_checked 9013 5 [2,2,3,751] (by decide +kernel)
  · exact @power_one 9013 5 (9013-1) [false,false,true,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 9013)^((9013-1)/2) ≠ 1 :=
      @power_ne_one 9013 5 ((9013-1)/2) [false,true,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 9013)^((9013-1)/3) ≠ 1 :=
      @power_ne_one 9013 5 ((9013-1)/3) [false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (5 : ZMod 9013)^((9013-1)/751) ≠ 1 :=
      @power_ne_one 9013 5 ((9013-1)/751) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime751,h751,True.intro⟩

theorem prime9067 : Nat.Prime 9067 := by
  apply prime_of_checked 9067 3 [2,3,1511] (by decide +kernel)
  · exact @power_one 9067 3 (9067-1) [false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9067)^((9067-1)/2) ≠ 1 :=
      @power_ne_one 9067 3 ((9067-1)/2) [true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 9067)^((9067-1)/3) ≠ 1 :=
      @power_ne_one 9067 3 ((9067-1)/3) [false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (3 : ZMod 9067)^((9067-1)/1511) ≠ 1 :=
      @power_ne_one 9067 3 ((9067-1)/1511) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1511,h1511,True.intro⟩

theorem prime9803 : Nat.Prime 9803 := by
  apply prime_of_checked 9803 2 [2,13,13,29] (by decide +kernel)
  · exact @power_one 9803 2 (9803-1) [false,true,false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9803)^((9803-1)/2) ≠ 1 :=
      @power_ne_one 9803 2 ((9803-1)/2) [true,false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 9803)^((9803-1)/13) ≠ 1 :=
      @power_ne_one 9803 2 ((9803-1)/13) [false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 9803)^((9803-1)/29) ≠ 1 :=
      @power_ne_one 9803 2 ((9803-1)/29) [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime13,h13,prime29,h29,True.intro⟩

theorem prime10091 : Nat.Prime 10091 := by
  apply prime_of_checked 10091 2 [2,5,1009] (by decide +kernel)
  · exact @power_one 10091 2 (10091-1) [false,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10091)^((10091-1)/2) ≠ 1 :=
      @power_ne_one 10091 2 ((10091-1)/2) [true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 10091)^((10091-1)/5) ≠ 1 :=
      @power_ne_one 10091 2 ((10091-1)/5) [false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (2 : ZMod 10091)^((10091-1)/1009) ≠ 1 :=
      @power_ne_one 10091 2 ((10091-1)/1009) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1009,h1009,True.intro⟩

theorem prime10429 : Nat.Prime 10429 := by
  apply prime_of_checked 10429 7 [2,2,3,11,79] (by decide +kernel)
  · exact @power_one 10429 7 (10429-1) [false,false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 10429)^((10429-1)/2) ≠ 1 :=
      @power_ne_one 10429 7 ((10429-1)/2) [false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 10429)^((10429-1)/3) ≠ 1 :=
      @power_ne_one 10429 7 ((10429-1)/3) [false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 10429)^((10429-1)/11) ≠ 1 :=
      @power_ne_one 10429 7 ((10429-1)/11) [false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (7 : ZMod 10429)^((10429-1)/79) ≠ 1 :=
      @power_ne_one 10429 7 ((10429-1)/79) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime79,h79,True.intro⟩

theorem prime10453 : Nat.Prime 10453 := by
  apply prime_of_checked 10453 5 [2,2,3,13,67] (by decide +kernel)
  · exact @power_one 10453 5 (10453-1) [false,false,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 10453)^((10453-1)/2) ≠ 1 :=
      @power_ne_one 10453 5 ((10453-1)/2) [false,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 10453)^((10453-1)/3) ≠ 1 :=
      @power_ne_one 10453 5 ((10453-1)/3) [false,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 10453)^((10453-1)/13) ≠ 1 :=
      @power_ne_one 10453 5 ((10453-1)/13) [false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 10453)^((10453-1)/67) ≠ 1 :=
      @power_ne_one 10453 5 ((10453-1)/67) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime67,h67,True.intro⟩

theorem prime10709 : Nat.Prime 10709 := by
  apply prime_of_checked 10709 2 [2,2,2677] (by decide +kernel)
  · exact @power_one 10709 2 (10709-1) [false,false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10709)^((10709-1)/2) ≠ 1 :=
      @power_ne_one 10709 2 ((10709-1)/2) [false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2677 : (2 : ZMod 10709)^((10709-1)/2677) ≠ 1 :=
      @power_ne_one 10709 2 ((10709-1)/2677) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2677,h2677,True.intro⟩

theorem prime11321 : Nat.Prime 11321 := by
  apply prime_of_checked 11321 3 [2,2,2,5,283] (by decide +kernel)
  · exact @power_one 11321 3 (11321-1) [false,false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11321)^((11321-1)/2) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/2) [false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 11321)^((11321-1)/5) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/5) [false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 11321)^((11321-1)/283) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/283) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime283,h283,True.intro⟩

theorem prime11399 : Nat.Prime 11399 := by
  apply prime_of_checked 11399 11 [2,41,139] (by decide +kernel)
  · exact @power_one 11399 11 (11399-1) [false,true,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 11399)^((11399-1)/2) ≠ 1 :=
      @power_ne_one 11399 11 ((11399-1)/2) [true,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (11 : ZMod 11399)^((11399-1)/41) ≠ 1 :=
      @power_ne_one 11399 11 ((11399-1)/41) [false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (11 : ZMod 11399)^((11399-1)/139) ≠ 1 :=
      @power_ne_one 11399 11 ((11399-1)/139) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime139,h139,True.intro⟩

theorem prime11939 : Nat.Prime 11939 := by
  apply prime_of_checked 11939 2 [2,47,127] (by decide +kernel)
  · exact @power_one 11939 2 (11939-1) [false,true,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11939)^((11939-1)/2) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/2) [true,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 11939)^((11939-1)/47) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/47) [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 11939)^((11939-1)/127) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/127) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime127,h127,True.intro⟩

end A154258.ThreePrime428339
