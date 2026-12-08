import Mathlib
import SharpPrime01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p227 : Nat.Prime 227 := by
  apply A154258.KernelPratt.prime_of_checked 227 2 [2,113] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 227 2 (227-1) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 227) ^ ((227-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227 2 ((227-1)/2) [true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 227) ^ ((227-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227 2 ((227-1)/113) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p113,h113,True.intro⟩

theorem p239 : Nat.Prime 239 := by
  apply A154258.KernelPratt.prime_of_checked 239 7 [2,7,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 239 7 (239-1) [false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 239) ^ ((239-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 239 7 ((239-1)/2) [true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 239) ^ ((239-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 239 7 ((239-1)/7) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 239) ^ ((239-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 239 7 ((239-1)/17) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p17,h17,True.intro⟩

theorem p241 : Nat.Prime 241 := by
  apply A154258.KernelPratt.prime_of_checked 241 7 [2,2,2,2,3,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 241 7 (241-1) [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 241) ^ ((241-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 241 7 ((241-1)/2) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 241) ^ ((241-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 241 7 ((241-1)/3) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 241) ^ ((241-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 241 7 ((241-1)/5) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p5,h5,True.intro⟩

theorem p251 : Nat.Prime 251 := by
  apply A154258.KernelPratt.prime_of_checked 251 6 [2,5,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 251 6 (251-1) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 251) ^ ((251-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251 6 ((251-1)/2) [true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 251) ^ ((251-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251 6 ((251-1)/5) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p5,h5,p5,h5,True.intro⟩

theorem p257 : Nat.Prime 257 := by
  apply A154258.KernelPratt.prime_of_checked 257 3 [2,2,2,2,2,2,2,2] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 257 3 (257-1) [false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 257) ^ ((257-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257 3 ((257-1)/2) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,True.intro⟩

theorem p263 : Nat.Prime 263 := by
  apply A154258.KernelPratt.prime_of_checked 263 5 [2,131] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 263 5 (263-1) [false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 263) ^ ((263-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 263 5 ((263-1)/2) [true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 263) ^ ((263-1)/131) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 263 5 ((263-1)/131) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p131,h131,True.intro⟩

theorem p269 : Nat.Prime 269 := by
  apply A154258.KernelPratt.prime_of_checked 269 2 [2,2,67] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 269 2 (269-1) [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 269) ^ ((269-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 269 2 ((269-1)/2) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 269) ^ ((269-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 269 2 ((269-1)/67) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p67,h67,True.intro⟩

theorem p271 : Nat.Prime 271 := by
  apply A154258.KernelPratt.prime_of_checked 271 6 [2,3,3,3,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 271 6 (271-1) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 271) ^ ((271-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/2) [true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 271) ^ ((271-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/3) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 271) ^ ((271-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/5) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p3,h3,p5,h5,True.intro⟩

theorem p277 : Nat.Prime 277 := by
  apply A154258.KernelPratt.prime_of_checked 277 5 [2,2,3,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 277 5 (277-1) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 277) ^ ((277-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 277 5 ((277-1)/2) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 277) ^ ((277-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 277 5 ((277-1)/3) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 277) ^ ((277-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 277 5 ((277-1)/23) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p23,h23,True.intro⟩

theorem p281 : Nat.Prime 281 := by
  apply A154258.KernelPratt.prime_of_checked 281 3 [2,2,2,5,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 281 3 (281-1) [false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 281) ^ ((281-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 281 3 ((281-1)/2) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 281) ^ ((281-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 281 3 ((281-1)/5) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 281) ^ ((281-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 281 3 ((281-1)/7) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p5,h5,p7,h7,True.intro⟩

theorem p293 : Nat.Prime 293 := by
  apply A154258.KernelPratt.prime_of_checked 293 2 [2,2,73] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 293 2 (293-1) [false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 293) ^ ((293-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 293 2 ((293-1)/2) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 293) ^ ((293-1)/73) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 293 2 ((293-1)/73) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p73,h73,True.intro⟩

theorem p307 : Nat.Prime 307 := by
  apply A154258.KernelPratt.prime_of_checked 307 5 [2,3,3,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 307 5 (307-1) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 307) ^ ((307-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/2) [true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 307) ^ ((307-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/3) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 307) ^ ((307-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/17) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p17,h17,True.intro⟩

theorem p311 : Nat.Prime 311 := by
  apply A154258.KernelPratt.prime_of_checked 311 17 [2,5,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 311 17 (311-1) [false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 311) ^ ((311-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/2) [true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 311) ^ ((311-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/5) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 311) ^ ((311-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/31) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p31,h31,True.intro⟩

theorem p317 : Nat.Prime 317 := by
  apply A154258.KernelPratt.prime_of_checked 317 2 [2,2,79] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 317 2 (317-1) [false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 317) ^ ((317-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 317 2 ((317-1)/2) [false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 317) ^ ((317-1)/79) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 317 2 ((317-1)/79) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p79,h79,True.intro⟩

theorem p337 : Nat.Prime 337 := by
  apply A154258.KernelPratt.prime_of_checked 337 10 [2,2,2,2,3,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 337 10 (337-1) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 337) ^ ((337-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 337 10 ((337-1)/2) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 337) ^ ((337-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 337 10 ((337-1)/3) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 337) ^ ((337-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 337 10 ((337-1)/7) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p7,h7,True.intro⟩

end A154258.SharpPrimes
