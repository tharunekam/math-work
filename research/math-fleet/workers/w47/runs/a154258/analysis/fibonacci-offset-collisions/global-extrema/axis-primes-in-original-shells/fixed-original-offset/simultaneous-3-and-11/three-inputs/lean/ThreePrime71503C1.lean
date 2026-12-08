import Mathlib
import ThreePrime71503C0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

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

theorem prime193 : Nat.Prime 193 := by
  apply prime_of_checked 193 5 [2,2,2,2,2,2,3] (by decide +kernel)
  · exact @power_one 193 5 (193-1) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 193)^((193-1)/2) ≠ 1 :=
      @power_ne_one 193 5 ((193-1)/2) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 193)^((193-1)/3) ≠ 1 :=
      @power_ne_one 193 5 ((193-1)/3) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,True.intro⟩

theorem prime197 : Nat.Prime 197 := by
  apply prime_of_checked 197 2 [2,2,7,7] (by decide +kernel)
  · exact @power_one 197 2 (197-1) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 197)^((197-1)/2) ≠ 1 :=
      @power_ne_one 197 2 ((197-1)/2) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 197)^((197-1)/7) ≠ 1 :=
      @power_ne_one 197 2 ((197-1)/7) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,True.intro⟩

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

theorem prime227 : Nat.Prime 227 := by
  apply prime_of_checked 227 2 [2,113] (by decide +kernel)
  · exact @power_one 227 2 (227-1) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 227)^((227-1)/2) ≠ 1 :=
      @power_ne_one 227 2 ((227-1)/2) [true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 227)^((227-1)/113) ≠ 1 :=
      @power_ne_one 227 2 ((227-1)/113) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime113,h113,True.intro⟩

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

theorem prime241 : Nat.Prime 241 := by
  apply prime_of_checked 241 7 [2,2,2,2,3,5] (by decide +kernel)
  · exact @power_one 241 7 (241-1) [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 241)^((241-1)/2) ≠ 1 :=
      @power_ne_one 241 7 ((241-1)/2) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 241)^((241-1)/3) ≠ 1 :=
      @power_ne_one 241 7 ((241-1)/3) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 241)^((241-1)/5) ≠ 1 :=
      @power_ne_one 241 7 ((241-1)/5) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,True.intro⟩

theorem prime251 : Nat.Prime 251 := by
  apply prime_of_checked 251 6 [2,5,5,5] (by decide +kernel)
  · exact @power_one 251 6 (251-1) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 251)^((251-1)/2) ≠ 1 :=
      @power_ne_one 251 6 ((251-1)/2) [true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 251)^((251-1)/5) ≠ 1 :=
      @power_ne_one 251 6 ((251-1)/5) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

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

theorem prime283 : Nat.Prime 283 := by
  apply prime_of_checked 283 3 [2,3,47] (by decide +kernel)
  · exact @power_one 283 3 (283-1) [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 283)^((283-1)/2) ≠ 1 :=
      @power_ne_one 283 3 ((283-1)/2) [true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 283)^((283-1)/3) ≠ 1 :=
      @power_ne_one 283 3 ((283-1)/3) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 283)^((283-1)/47) ≠ 1 :=
      @power_ne_one 283 3 ((283-1)/47) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime47,h47,True.intro⟩

theorem prime293 : Nat.Prime 293 := by
  apply prime_of_checked 293 2 [2,2,73] (by decide +kernel)
  · exact @power_one 293 2 (293-1) [false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 293)^((293-1)/2) ≠ 1 :=
      @power_ne_one 293 2 ((293-1)/2) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 293)^((293-1)/73) ≠ 1 :=
      @power_ne_one 293 2 ((293-1)/73) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime73,h73,True.intro⟩

theorem prime307 : Nat.Prime 307 := by
  apply prime_of_checked 307 5 [2,3,3,17] (by decide +kernel)
  · exact @power_one 307 5 (307-1) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 307)^((307-1)/2) ≠ 1 :=
      @power_ne_one 307 5 ((307-1)/2) [true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 307)^((307-1)/3) ≠ 1 :=
      @power_ne_one 307 5 ((307-1)/3) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 307)^((307-1)/17) ≠ 1 :=
      @power_ne_one 307 5 ((307-1)/17) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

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

theorem prime367 : Nat.Prime 367 := by
  apply prime_of_checked 367 6 [2,3,61] (by decide +kernel)
  · exact @power_one 367 6 (367-1) [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 367)^((367-1)/2) ≠ 1 :=
      @power_ne_one 367 6 ((367-1)/2) [true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 367)^((367-1)/3) ≠ 1 :=
      @power_ne_one 367 6 ((367-1)/3) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 367)^((367-1)/61) ≠ 1 :=
      @power_ne_one 367 6 ((367-1)/61) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime61,h61,True.intro⟩

theorem prime373 : Nat.Prime 373 := by
  apply prime_of_checked 373 2 [2,2,3,31] (by decide +kernel)
  · exact @power_one 373 2 (373-1) [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 373)^((373-1)/2) ≠ 1 :=
      @power_ne_one 373 2 ((373-1)/2) [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 373)^((373-1)/3) ≠ 1 :=
      @power_ne_one 373 2 ((373-1)/3) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 373)^((373-1)/31) ≠ 1 :=
      @power_ne_one 373 2 ((373-1)/31) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime31,h31,True.intro⟩

theorem prime397 : Nat.Prime 397 := by
  apply prime_of_checked 397 5 [2,2,3,3,11] (by decide +kernel)
  · exact @power_one 397 5 (397-1) [false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 397)^((397-1)/2) ≠ 1 :=
      @power_ne_one 397 5 ((397-1)/2) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 397)^((397-1)/3) ≠ 1 :=
      @power_ne_one 397 5 ((397-1)/3) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 397)^((397-1)/11) ≠ 1 :=
      @power_ne_one 397 5 ((397-1)/11) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime401 : Nat.Prime 401 := by
  apply prime_of_checked 401 3 [2,2,2,2,5,5] (by decide +kernel)
  · exact @power_one 401 3 (401-1) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 401)^((401-1)/2) ≠ 1 :=
      @power_ne_one 401 3 ((401-1)/2) [false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 401)^((401-1)/5) ≠ 1 :=
      @power_ne_one 401 3 ((401-1)/5) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,True.intro⟩

theorem prime421 : Nat.Prime 421 := by
  apply prime_of_checked 421 2 [2,2,3,5,7] (by decide +kernel)
  · exact @power_one 421 2 (421-1) [false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421)^((421-1)/2) ≠ 1 :=
      @power_ne_one 421 2 ((421-1)/2) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421)^((421-1)/3) ≠ 1 :=
      @power_ne_one 421 2 ((421-1)/3) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 421)^((421-1)/5) ≠ 1 :=
      @power_ne_one 421 2 ((421-1)/5) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421)^((421-1)/7) ≠ 1 :=
      @power_ne_one 421 2 ((421-1)/7) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,True.intro⟩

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

theorem prime487 : Nat.Prime 487 := by
  apply prime_of_checked 487 3 [2,3,3,3,3,3] (by decide +kernel)
  · exact @power_one 487 3 (487-1) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 487)^((487-1)/2) ≠ 1 :=
      @power_ne_one 487 3 ((487-1)/2) [true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 487)^((487-1)/3) ≠ 1 :=
      @power_ne_one 487 3 ((487-1)/3) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime491 : Nat.Prime 491 := by
  apply prime_of_checked 491 2 [2,5,7,7] (by decide +kernel)
  · exact @power_one 491 2 (491-1) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 491)^((491-1)/2) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/2) [true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 491)^((491-1)/5) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/5) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 491)^((491-1)/7) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/7) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime7,h7,True.intro⟩

theorem prime503 : Nat.Prime 503 := by
  apply prime_of_checked 503 5 [2,251] (by decide +kernel)
  · exact @power_one 503 5 (503-1) [false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 503)^((503-1)/2) ≠ 1 :=
      @power_ne_one 503 5 ((503-1)/2) [true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (5 : ZMod 503)^((503-1)/251) ≠ 1 :=
      @power_ne_one 503 5 ((503-1)/251) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime251,h251,True.intro⟩

theorem prime523 : Nat.Prime 523 := by
  apply prime_of_checked 523 2 [2,3,3,29] (by decide +kernel)
  · exact @power_one 523 2 (523-1) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 523)^((523-1)/2) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/2) [true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 523)^((523-1)/3) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/3) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 523)^((523-1)/29) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/29) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime563 : Nat.Prime 563 := by
  apply prime_of_checked 563 2 [2,281] (by decide +kernel)
  · exact @power_one 563 2 (563-1) [false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 563)^((563-1)/2) ≠ 1 :=
      @power_ne_one 563 2 ((563-1)/2) [true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 563)^((563-1)/281) ≠ 1 :=
      @power_ne_one 563 2 ((563-1)/281) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime281,h281,True.intro⟩

end A154258.ThreePrime71503
