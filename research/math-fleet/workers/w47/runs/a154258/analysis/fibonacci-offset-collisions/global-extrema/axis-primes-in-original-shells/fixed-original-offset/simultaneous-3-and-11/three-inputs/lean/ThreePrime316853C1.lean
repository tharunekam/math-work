import Mathlib
import ThreePrime316853C0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime181 : Nat.Prime 181 := by
  apply prime_of_checked 181 2 [2,2,3,3,5] (by decide +kernel)
  · exact @power_one 181 2 (181-1) [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 181)^((181-1)/2) ≠ 1 :=
      @power_ne_one 181 2 ((181-1)/2) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 181)^((181-1)/3) ≠ 1 :=
      @power_ne_one 181 2 ((181-1)/3) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 181)^((181-1)/5) ≠ 1 :=
      @power_ne_one 181 2 ((181-1)/5) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime191 : Nat.Prime 191 := by
  apply prime_of_checked 191 19 [2,5,19] (by decide +kernel)
  · exact @power_one 191 19 (191-1) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 191)^((191-1)/2) ≠ 1 :=
      @power_ne_one 191 19 ((191-1)/2) [true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 191)^((191-1)/5) ≠ 1 :=
      @power_ne_one 191 19 ((191-1)/5) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (19 : ZMod 191)^((191-1)/19) ≠ 1 :=
      @power_ne_one 191 19 ((191-1)/19) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime19,h19,True.intro⟩

theorem prime199 : Nat.Prime 199 := by
  apply prime_of_checked 199 3 [2,3,3,11] (by decide +kernel)
  · exact @power_one 199 3 (199-1) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 199)^((199-1)/2) ≠ 1 :=
      @power_ne_one 199 3 ((199-1)/2) [true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 199)^((199-1)/3) ≠ 1 :=
      @power_ne_one 199 3 ((199-1)/3) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 199)^((199-1)/11) ≠ 1 :=
      @power_ne_one 199 3 ((199-1)/11) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime211 : Nat.Prime 211 := by
  apply prime_of_checked 211 2 [2,3,5,7] (by decide +kernel)
  · exact @power_one 211 2 (211-1) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 211)^((211-1)/2) ≠ 1 :=
      @power_ne_one 211 2 ((211-1)/2) [true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 211)^((211-1)/3) ≠ 1 :=
      @power_ne_one 211 2 ((211-1)/3) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 211)^((211-1)/5) ≠ 1 :=
      @power_ne_one 211 2 ((211-1)/5) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 211)^((211-1)/7) ≠ 1 :=
      @power_ne_one 211 2 ((211-1)/7) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,True.intro⟩

theorem prime223 : Nat.Prime 223 := by
  apply prime_of_checked 223 3 [2,3,37] (by decide +kernel)
  · exact @power_one 223 3 (223-1) [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 223)^((223-1)/2) ≠ 1 :=
      @power_ne_one 223 3 ((223-1)/2) [true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 223)^((223-1)/3) ≠ 1 :=
      @power_ne_one 223 3 ((223-1)/3) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 223)^((223-1)/37) ≠ 1 :=
      @power_ne_one 223 3 ((223-1)/37) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime37,h37,True.intro⟩

theorem prime229 : Nat.Prime 229 := by
  apply prime_of_checked 229 6 [2,2,3,19] (by decide +kernel)
  · exact @power_one 229 6 (229-1) [false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 229)^((229-1)/2) ≠ 1 :=
      @power_ne_one 229 6 ((229-1)/2) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 229)^((229-1)/3) ≠ 1 :=
      @power_ne_one 229 6 ((229-1)/3) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 229)^((229-1)/19) ≠ 1 :=
      @power_ne_one 229 6 ((229-1)/19) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime19,h19,True.intro⟩

theorem prime233 : Nat.Prime 233 := by
  apply prime_of_checked 233 3 [2,2,2,29] (by decide +kernel)
  · exact @power_one 233 3 (233-1) [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 233)^((233-1)/2) ≠ 1 :=
      @power_ne_one 233 3 ((233-1)/2) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 233)^((233-1)/29) ≠ 1 :=
      @power_ne_one 233 3 ((233-1)/29) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,True.intro⟩

theorem prime239 : Nat.Prime 239 := by
  apply prime_of_checked 239 7 [2,7,17] (by decide +kernel)
  · exact @power_one 239 7 (239-1) [false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 239)^((239-1)/2) ≠ 1 :=
      @power_ne_one 239 7 ((239-1)/2) [true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 239)^((239-1)/7) ≠ 1 :=
      @power_ne_one 239 7 ((239-1)/7) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 239)^((239-1)/17) ≠ 1 :=
      @power_ne_one 239 7 ((239-1)/17) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime17,h17,True.intro⟩

theorem prime251 : Nat.Prime 251 := by
  apply prime_of_checked 251 6 [2,5,5,5] (by decide +kernel)
  · exact @power_one 251 6 (251-1) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 251)^((251-1)/2) ≠ 1 :=
      @power_ne_one 251 6 ((251-1)/2) [true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 251)^((251-1)/5) ≠ 1 :=
      @power_ne_one 251 6 ((251-1)/5) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

theorem prime257 : Nat.Prime 257 := by
  apply prime_of_checked 257 3 [2,2,2,2,2,2,2,2] (by decide +kernel)
  · exact @power_one 257 3 (257-1) [false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 257)^((257-1)/2) ≠ 1 :=
      @power_ne_one 257 3 ((257-1)/2) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,True.intro⟩

theorem prime263 : Nat.Prime 263 := by
  apply prime_of_checked 263 5 [2,131] (by decide +kernel)
  · exact @power_one 263 5 (263-1) [false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 263)^((263-1)/2) ≠ 1 :=
      @power_ne_one 263 5 ((263-1)/2) [true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 263)^((263-1)/131) ≠ 1 :=
      @power_ne_one 263 5 ((263-1)/131) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime131,h131,True.intro⟩

theorem prime269 : Nat.Prime 269 := by
  apply prime_of_checked 269 2 [2,2,67] (by decide +kernel)
  · exact @power_one 269 2 (269-1) [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 269)^((269-1)/2) ≠ 1 :=
      @power_ne_one 269 2 ((269-1)/2) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 269)^((269-1)/67) ≠ 1 :=
      @power_ne_one 269 2 ((269-1)/67) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime67,h67,True.intro⟩

theorem prime271 : Nat.Prime 271 := by
  apply prime_of_checked 271 6 [2,3,3,3,5] (by decide +kernel)
  · exact @power_one 271 6 (271-1) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 271)^((271-1)/2) ≠ 1 :=
      @power_ne_one 271 6 ((271-1)/2) [true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 271)^((271-1)/3) ≠ 1 :=
      @power_ne_one 271 6 ((271-1)/3) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 271)^((271-1)/5) ≠ 1 :=
      @power_ne_one 271 6 ((271-1)/5) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime277 : Nat.Prime 277 := by
  apply prime_of_checked 277 5 [2,2,3,23] (by decide +kernel)
  · exact @power_one 277 5 (277-1) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 277)^((277-1)/2) ≠ 1 :=
      @power_ne_one 277 5 ((277-1)/2) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 277)^((277-1)/3) ≠ 1 :=
      @power_ne_one 277 5 ((277-1)/3) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 277)^((277-1)/23) ≠ 1 :=
      @power_ne_one 277 5 ((277-1)/23) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime23,h23,True.intro⟩

theorem prime281 : Nat.Prime 281 := by
  apply prime_of_checked 281 3 [2,2,2,5,7] (by decide +kernel)
  · exact @power_one 281 3 (281-1) [false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 281)^((281-1)/2) ≠ 1 :=
      @power_ne_one 281 3 ((281-1)/2) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 281)^((281-1)/5) ≠ 1 :=
      @power_ne_one 281 3 ((281-1)/5) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 281)^((281-1)/7) ≠ 1 :=
      @power_ne_one 281 3 ((281-1)/7) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,True.intro⟩

theorem prime293 : Nat.Prime 293 := by
  apply prime_of_checked 293 2 [2,2,73] (by decide +kernel)
  · exact @power_one 293 2 (293-1) [false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 293)^((293-1)/2) ≠ 1 :=
      @power_ne_one 293 2 ((293-1)/2) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 293)^((293-1)/73) ≠ 1 :=
      @power_ne_one 293 2 ((293-1)/73) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime73,h73,True.intro⟩

theorem prime311 : Nat.Prime 311 := by
  apply prime_of_checked 311 17 [2,5,31] (by decide +kernel)
  · exact @power_one 311 17 (311-1) [false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 311)^((311-1)/2) ≠ 1 :=
      @power_ne_one 311 17 ((311-1)/2) [true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 311)^((311-1)/5) ≠ 1 :=
      @power_ne_one 311 17 ((311-1)/5) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 311)^((311-1)/31) ≠ 1 :=
      @power_ne_one 311 17 ((311-1)/31) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime31,h31,True.intro⟩

theorem prime313 : Nat.Prime 313 := by
  apply prime_of_checked 313 10 [2,2,2,3,13] (by decide +kernel)
  · exact @power_one 313 10 (313-1) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 313)^((313-1)/2) ≠ 1 :=
      @power_ne_one 313 10 ((313-1)/2) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 313)^((313-1)/3) ≠ 1 :=
      @power_ne_one 313 10 ((313-1)/3) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 313)^((313-1)/13) ≠ 1 :=
      @power_ne_one 313 10 ((313-1)/13) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,True.intro⟩

theorem prime331 : Nat.Prime 331 := by
  apply prime_of_checked 331 3 [2,3,5,11] (by decide +kernel)
  · exact @power_one 331 3 (331-1) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 331)^((331-1)/2) ≠ 1 :=
      @power_ne_one 331 3 ((331-1)/2) [true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 331)^((331-1)/3) ≠ 1 :=
      @power_ne_one 331 3 ((331-1)/3) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 331)^((331-1)/5) ≠ 1 :=
      @power_ne_one 331 3 ((331-1)/5) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 331)^((331-1)/11) ≠ 1 :=
      @power_ne_one 331 3 ((331-1)/11) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime337 : Nat.Prime 337 := by
  apply prime_of_checked 337 10 [2,2,2,2,3,7] (by decide +kernel)
  · exact @power_one 337 10 (337-1) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 337)^((337-1)/2) ≠ 1 :=
      @power_ne_one 337 10 ((337-1)/2) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 337)^((337-1)/3) ≠ 1 :=
      @power_ne_one 337 10 ((337-1)/3) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 337)^((337-1)/7) ≠ 1 :=
      @power_ne_one 337 10 ((337-1)/7) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,True.intro⟩

theorem prime347 : Nat.Prime 347 := by
  apply prime_of_checked 347 2 [2,173] (by decide +kernel)
  · exact @power_one 347 2 (347-1) [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 347)^((347-1)/2) ≠ 1 :=
      @power_ne_one 347 2 ((347-1)/2) [true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 347)^((347-1)/173) ≠ 1 :=
      @power_ne_one 347 2 ((347-1)/173) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime173,h173,True.intro⟩

theorem prime349 : Nat.Prime 349 := by
  apply prime_of_checked 349 2 [2,2,3,29] (by decide +kernel)
  · exact @power_one 349 2 (349-1) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 349)^((349-1)/2) ≠ 1 :=
      @power_ne_one 349 2 ((349-1)/2) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 349)^((349-1)/3) ≠ 1 :=
      @power_ne_one 349 2 ((349-1)/3) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 349)^((349-1)/29) ≠ 1 :=
      @power_ne_one 349 2 ((349-1)/29) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime29,h29,True.intro⟩

theorem prime353 : Nat.Prime 353 := by
  apply prime_of_checked 353 3 [2,2,2,2,2,11] (by decide +kernel)
  · exact @power_one 353 3 (353-1) [false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 353)^((353-1)/2) ≠ 1 :=
      @power_ne_one 353 3 ((353-1)/2) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 353)^((353-1)/11) ≠ 1 :=
      @power_ne_one 353 3 ((353-1)/11) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,True.intro⟩

theorem prime359 : Nat.Prime 359 := by
  apply prime_of_checked 359 7 [2,179] (by decide +kernel)
  · exact @power_one 359 7 (359-1) [false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 359)^((359-1)/2) ≠ 1 :=
      @power_ne_one 359 7 ((359-1)/2) [true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (7 : ZMod 359)^((359-1)/179) ≠ 1 :=
      @power_ne_one 359 7 ((359-1)/179) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime179,h179,True.intro⟩

theorem prime379 : Nat.Prime 379 := by
  apply prime_of_checked 379 2 [2,3,3,3,7] (by decide +kernel)
  · exact @power_one 379 2 (379-1) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 379)^((379-1)/2) ≠ 1 :=
      @power_ne_one 379 2 ((379-1)/2) [true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 379)^((379-1)/3) ≠ 1 :=
      @power_ne_one 379 2 ((379-1)/3) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 379)^((379-1)/7) ≠ 1 :=
      @power_ne_one 379 2 ((379-1)/7) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

theorem prime383 : Nat.Prime 383 := by
  apply prime_of_checked 383 5 [2,191] (by decide +kernel)
  · exact @power_one 383 5 (383-1) [false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 383)^((383-1)/2) ≠ 1 :=
      @power_ne_one 383 5 ((383-1)/2) [true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (5 : ZMod 383)^((383-1)/191) ≠ 1 :=
      @power_ne_one 383 5 ((383-1)/191) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime191,h191,True.intro⟩

theorem prime389 : Nat.Prime 389 := by
  apply prime_of_checked 389 2 [2,2,97] (by decide +kernel)
  · exact @power_one 389 2 (389-1) [false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 389)^((389-1)/2) ≠ 1 :=
      @power_ne_one 389 2 ((389-1)/2) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 389)^((389-1)/97) ≠ 1 :=
      @power_ne_one 389 2 ((389-1)/97) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime97,h97,True.intro⟩

theorem prime401 : Nat.Prime 401 := by
  apply prime_of_checked 401 3 [2,2,2,2,5,5] (by decide +kernel)
  · exact @power_one 401 3 (401-1) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 401)^((401-1)/2) ≠ 1 :=
      @power_ne_one 401 3 ((401-1)/2) [false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 401)^((401-1)/5) ≠ 1 :=
      @power_ne_one 401 3 ((401-1)/5) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,True.intro⟩

theorem prime409 : Nat.Prime 409 := by
  apply prime_of_checked 409 21 [2,2,2,3,17] (by decide +kernel)
  · exact @power_one 409 21 (409-1) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (21 : ZMod 409)^((409-1)/2) ≠ 1 :=
      @power_ne_one 409 21 ((409-1)/2) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 409)^((409-1)/3) ≠ 1 :=
      @power_ne_one 409 21 ((409-1)/3) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (21 : ZMod 409)^((409-1)/17) ≠ 1 :=
      @power_ne_one 409 21 ((409-1)/17) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,True.intro⟩

theorem prime419 : Nat.Prime 419 := by
  apply prime_of_checked 419 2 [2,11,19] (by decide +kernel)
  · exact @power_one 419 2 (419-1) [false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 419)^((419-1)/2) ≠ 1 :=
      @power_ne_one 419 2 ((419-1)/2) [true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 419)^((419-1)/11) ≠ 1 :=
      @power_ne_one 419 2 ((419-1)/11) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 419)^((419-1)/19) ≠ 1 :=
      @power_ne_one 419 2 ((419-1)/19) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime19,h19,True.intro⟩

theorem prime431 : Nat.Prime 431 := by
  apply prime_of_checked 431 7 [2,5,43] (by decide +kernel)
  · exact @power_one 431 7 (431-1) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 431)^((431-1)/2) ≠ 1 :=
      @power_ne_one 431 7 ((431-1)/2) [true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 431)^((431-1)/5) ≠ 1 :=
      @power_ne_one 431 7 ((431-1)/5) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 431)^((431-1)/43) ≠ 1 :=
      @power_ne_one 431 7 ((431-1)/43) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime43,h43,True.intro⟩

theorem prime433 : Nat.Prime 433 := by
  apply prime_of_checked 433 5 [2,2,2,2,3,3,3] (by decide +kernel)
  · exact @power_one 433 5 (433-1) [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 433)^((433-1)/2) ≠ 1 :=
      @power_ne_one 433 5 ((433-1)/2) [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 433)^((433-1)/3) ≠ 1 :=
      @power_ne_one 433 5 ((433-1)/3) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime439 : Nat.Prime 439 := by
  apply prime_of_checked 439 15 [2,3,73] (by decide +kernel)
  · exact @power_one 439 15 (439-1) [false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 439)^((439-1)/2) ≠ 1 :=
      @power_ne_one 439 15 ((439-1)/2) [true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 439)^((439-1)/3) ≠ 1 :=
      @power_ne_one 439 15 ((439-1)/3) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (15 : ZMod 439)^((439-1)/73) ≠ 1 :=
      @power_ne_one 439 15 ((439-1)/73) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime73,h73,True.intro⟩

theorem prime443 : Nat.Prime 443 := by
  apply prime_of_checked 443 2 [2,13,17] (by decide +kernel)
  · exact @power_one 443 2 (443-1) [false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 443)^((443-1)/2) ≠ 1 :=
      @power_ne_one 443 2 ((443-1)/2) [true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 443)^((443-1)/13) ≠ 1 :=
      @power_ne_one 443 2 ((443-1)/13) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 443)^((443-1)/17) ≠ 1 :=
      @power_ne_one 443 2 ((443-1)/17) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime17,h17,True.intro⟩

theorem prime449 : Nat.Prime 449 := by
  apply prime_of_checked 449 3 [2,2,2,2,2,2,7] (by decide +kernel)
  · exact @power_one 449 3 (449-1) [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 449)^((449-1)/2) ≠ 1 :=
      @power_ne_one 449 3 ((449-1)/2) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 449)^((449-1)/7) ≠ 1 :=
      @power_ne_one 449 3 ((449-1)/7) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,True.intro⟩

theorem prime463 : Nat.Prime 463 := by
  apply prime_of_checked 463 3 [2,3,7,11] (by decide +kernel)
  · exact @power_one 463 3 (463-1) [false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 463)^((463-1)/2) ≠ 1 :=
      @power_ne_one 463 3 ((463-1)/2) [true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 463)^((463-1)/3) ≠ 1 :=
      @power_ne_one 463 3 ((463-1)/3) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 463)^((463-1)/7) ≠ 1 :=
      @power_ne_one 463 3 ((463-1)/7) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 463)^((463-1)/11) ≠ 1 :=
      @power_ne_one 463 3 ((463-1)/11) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,True.intro⟩

theorem prime467 : Nat.Prime 467 := by
  apply prime_of_checked 467 2 [2,233] (by decide +kernel)
  · exact @power_one 467 2 (467-1) [false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 467)^((467-1)/2) ≠ 1 :=
      @power_ne_one 467 2 ((467-1)/2) [true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 467)^((467-1)/233) ≠ 1 :=
      @power_ne_one 467 2 ((467-1)/233) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime233,h233,True.intro⟩

theorem prime479 : Nat.Prime 479 := by
  apply prime_of_checked 479 13 [2,239] (by decide +kernel)
  · exact @power_one 479 13 (479-1) [false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 479)^((479-1)/2) ≠ 1 :=
      @power_ne_one 479 13 ((479-1)/2) [true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (13 : ZMod 479)^((479-1)/239) ≠ 1 :=
      @power_ne_one 479 13 ((479-1)/239) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime239,h239,True.intro⟩

theorem prime487 : Nat.Prime 487 := by
  apply prime_of_checked 487 3 [2,3,3,3,3,3] (by decide +kernel)
  · exact @power_one 487 3 (487-1) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 487)^((487-1)/2) ≠ 1 :=
      @power_ne_one 487 3 ((487-1)/2) [true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 487)^((487-1)/3) ≠ 1 :=
      @power_ne_one 487 3 ((487-1)/3) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime499 : Nat.Prime 499 := by
  apply prime_of_checked 499 7 [2,3,83] (by decide +kernel)
  · exact @power_one 499 7 (499-1) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 499)^((499-1)/2) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/2) [true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 499)^((499-1)/3) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/3) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 499)^((499-1)/83) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/83) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime83,h83,True.intro⟩

end A154258.ThreePrime316853
