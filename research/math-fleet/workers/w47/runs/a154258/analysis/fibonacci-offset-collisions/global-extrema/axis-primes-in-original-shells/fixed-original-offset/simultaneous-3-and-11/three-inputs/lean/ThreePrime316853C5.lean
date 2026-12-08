import Mathlib
import ThreePrime316853C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime15073 : Nat.Prime 15073 := by
  apply prime_of_checked 15073 5 [2,2,2,2,2,3,157] (by decide +kernel)
  · exact @power_one 15073 5 (15073-1) [false,false,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15073)^((15073-1)/2) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/2) [false,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15073)^((15073-1)/3) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/3) [false,false,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (5 : ZMod 15073)^((15073-1)/157) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/157) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime157,h157,True.intro⟩

theorem prime15733 : Nat.Prime 15733 := by
  apply prime_of_checked 15733 6 [2,2,3,3,19,23] (by decide +kernel)
  · exact @power_one 15733 6 (15733-1) [false,false,true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 15733)^((15733-1)/2) ≠ 1 :=
      @power_ne_one 15733 6 ((15733-1)/2) [false,true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 15733)^((15733-1)/3) ≠ 1 :=
      @power_ne_one 15733 6 ((15733-1)/3) [false,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 15733)^((15733-1)/19) ≠ 1 :=
      @power_ne_one 15733 6 ((15733-1)/19) [false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 15733)^((15733-1)/23) ≠ 1 :=
      @power_ne_one 15733 6 ((15733-1)/23) [false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime23,h23,True.intro⟩

theorem prime15859 : Nat.Prime 15859 := by
  apply prime_of_checked 15859 2 [2,3,3,881] (by decide +kernel)
  · exact @power_one 15859 2 (15859-1) [false,true,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15859)^((15859-1)/2) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/2) [true,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15859)^((15859-1)/3) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/3) [false,true,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h881 : (2 : ZMod 15859)^((15859-1)/881) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/881) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime881,h881,True.intro⟩

theorem prime18133 : Nat.Prime 18133 := by
  apply prime_of_checked 18133 5 [2,2,3,1511] (by decide +kernel)
  · exact @power_one 18133 5 (18133-1) [false,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 18133)^((18133-1)/2) ≠ 1 :=
      @power_ne_one 18133 5 ((18133-1)/2) [false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 18133)^((18133-1)/3) ≠ 1 :=
      @power_ne_one 18133 5 ((18133-1)/3) [false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (5 : ZMod 18133)^((18133-1)/1511) ≠ 1 :=
      @power_ne_one 18133 5 ((18133-1)/1511) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1511,h1511,True.intro⟩

theorem prime18713 : Nat.Prime 18713 := by
  apply prime_of_checked 18713 3 [2,2,2,2339] (by decide +kernel)
  · exact @power_one 18713 3 (18713-1) [false,false,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 18713)^((18713-1)/2) ≠ 1 :=
      @power_ne_one 18713 3 ((18713-1)/2) [false,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2339 : (3 : ZMod 18713)^((18713-1)/2339) ≠ 1 :=
      @power_ne_one 18713 3 ((18713-1)/2339) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2339,h2339,True.intro⟩

theorem prime19709 : Nat.Prime 19709 := by
  apply prime_of_checked 19709 2 [2,2,13,379] (by decide +kernel)
  · exact @power_one 19709 2 (19709-1) [false,false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19709)^((19709-1)/2) ≠ 1 :=
      @power_ne_one 19709 2 ((19709-1)/2) [false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 19709)^((19709-1)/13) ≠ 1 :=
      @power_ne_one 19709 2 ((19709-1)/13) [false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 19709)^((19709-1)/379) ≠ 1 :=
      @power_ne_one 19709 2 ((19709-1)/379) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime379,h379,True.intro⟩

theorem prime20393 : Nat.Prime 20393 := by
  apply prime_of_checked 20393 3 [2,2,2,2549] (by decide +kernel)
  · exact @power_one 20393 3 (20393-1) [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20393)^((20393-1)/2) ≠ 1 :=
      @power_ne_one 20393 3 ((20393-1)/2) [false,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2549 : (3 : ZMod 20393)^((20393-1)/2549) ≠ 1 :=
      @power_ne_one 20393 3 ((20393-1)/2549) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2549,h2549,True.intro⟩

theorem prime22973 : Nat.Prime 22973 := by
  apply prime_of_checked 22973 2 [2,2,5743] (by decide +kernel)
  · exact @power_one 22973 2 (22973-1) [false,false,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22973)^((22973-1)/2) ≠ 1 :=
      @power_ne_one 22973 2 ((22973-1)/2) [false,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5743 : (2 : ZMod 22973)^((22973-1)/5743) ≠ 1 :=
      @power_ne_one 22973 2 ((22973-1)/5743) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5743,h5743,True.intro⟩

theorem prime23747 : Nat.Prime 23747 := by
  apply prime_of_checked 23747 2 [2,31,383] (by decide +kernel)
  · exact @power_one 23747 2 (23747-1) [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23747)^((23747-1)/2) ≠ 1 :=
      @power_ne_one 23747 2 ((23747-1)/2) [true,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 23747)^((23747-1)/31) ≠ 1 :=
      @power_ne_one 23747 2 ((23747-1)/31) [false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h383 : (2 : ZMod 23747)^((23747-1)/383) ≠ 1 :=
      @power_ne_one 23747 2 ((23747-1)/383) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime383,h383,True.intro⟩

theorem prime23833 : Nat.Prime 23833 := by
  apply prime_of_checked 23833 5 [2,2,2,3,3,331] (by decide +kernel)
  · exact @power_one 23833 5 (23833-1) [false,false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 23833)^((23833-1)/2) ≠ 1 :=
      @power_ne_one 23833 5 ((23833-1)/2) [false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23833)^((23833-1)/3) ≠ 1 :=
      @power_ne_one 23833 5 ((23833-1)/3) [false,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h331 : (5 : ZMod 23833)^((23833-1)/331) ≠ 1 :=
      @power_ne_one 23833 5 ((23833-1)/331) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime331,h331,True.intro⟩

theorem prime24137 : Nat.Prime 24137 := by
  apply prime_of_checked 24137 3 [2,2,2,7,431] (by decide +kernel)
  · exact @power_one 24137 3 (24137-1) [false,false,false,true,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 24137)^((24137-1)/2) ≠ 1 :=
      @power_ne_one 24137 3 ((24137-1)/2) [false,false,true,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 24137)^((24137-1)/7) ≠ 1 :=
      @power_ne_one 24137 3 ((24137-1)/7) [false,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (3 : ZMod 24137)^((24137-1)/431) ≠ 1 :=
      @power_ne_one 24137 3 ((24137-1)/431) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime431,h431,True.intro⟩

theorem prime24499 : Nat.Prime 24499 := by
  apply prime_of_checked 24499 2 [2,3,3,1361] (by decide +kernel)
  · exact @power_one 24499 2 (24499-1) [false,true,false,false,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24499)^((24499-1)/2) ≠ 1 :=
      @power_ne_one 24499 2 ((24499-1)/2) [true,false,false,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 24499)^((24499-1)/3) ≠ 1 :=
      @power_ne_one 24499 2 ((24499-1)/3) [false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1361 : (2 : ZMod 24499)^((24499-1)/1361) ≠ 1 :=
      @power_ne_one 24499 2 ((24499-1)/1361) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime1361,h1361,True.intro⟩

theorem prime24697 : Nat.Prime 24697 := by
  apply prime_of_checked 24697 5 [2,2,2,3,3,7,7,7] (by decide +kernel)
  · exact @power_one 24697 5 (24697-1) [false,false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 24697)^((24697-1)/2) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/2) [false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 24697)^((24697-1)/3) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/3) [false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 24697)^((24697-1)/7) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/7) [false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime7,h7,True.intro⟩

theorem prime24709 : Nat.Prime 24709 := by
  apply prime_of_checked 24709 2 [2,2,3,29,71] (by decide +kernel)
  · exact @power_one 24709 2 (24709-1) [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24709)^((24709-1)/2) ≠ 1 :=
      @power_ne_one 24709 2 ((24709-1)/2) [false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 24709)^((24709-1)/3) ≠ 1 :=
      @power_ne_one 24709 2 ((24709-1)/3) [false,false,true,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 24709)^((24709-1)/29) ≠ 1 :=
      @power_ne_one 24709 2 ((24709-1)/29) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 24709)^((24709-1)/71) ≠ 1 :=
      @power_ne_one 24709 2 ((24709-1)/71) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime29,h29,prime71,h71,True.intro⟩

theorem prime26251 : Nat.Prime 26251 := by
  apply prime_of_checked 26251 2 [2,3,5,5,5,5,7] (by decide +kernel)
  · exact @power_one 26251 2 (26251-1) [false,true,false,true,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 26251)^((26251-1)/2) ≠ 1 :=
      @power_ne_one 26251 2 ((26251-1)/2) [true,false,true,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 26251)^((26251-1)/3) ≠ 1 :=
      @power_ne_one 26251 2 ((26251-1)/3) [false,true,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 26251)^((26251-1)/5) ≠ 1 :=
      @power_ne_one 26251 2 ((26251-1)/5) [false,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 26251)^((26251-1)/7) ≠ 1 :=
      @power_ne_one 26251 2 ((26251-1)/7) [false,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

theorem prime27259 : Nat.Prime 27259 := by
  apply prime_of_checked 27259 2 [2,3,7,11,59] (by decide +kernel)
  · exact @power_one 27259 2 (27259-1) [false,true,false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 27259)^((27259-1)/2) ≠ 1 :=
      @power_ne_one 27259 2 ((27259-1)/2) [true,false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 27259)^((27259-1)/3) ≠ 1 :=
      @power_ne_one 27259 2 ((27259-1)/3) [false,true,true,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 27259)^((27259-1)/7) ≠ 1 :=
      @power_ne_one 27259 2 ((27259-1)/7) [false,true,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 27259)^((27259-1)/11) ≠ 1 :=
      @power_ne_one 27259 2 ((27259-1)/11) [false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 27259)^((27259-1)/59) ≠ 1 :=
      @power_ne_one 27259 2 ((27259-1)/59) [false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime59,h59,True.intro⟩

theorem prime27397 : Nat.Prime 27397 := by
  apply prime_of_checked 27397 2 [2,2,3,3,761] (by decide +kernel)
  · exact @power_one 27397 2 (27397-1) [false,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 27397)^((27397-1)/2) ≠ 1 :=
      @power_ne_one 27397 2 ((27397-1)/2) [false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 27397)^((27397-1)/3) ≠ 1 :=
      @power_ne_one 27397 2 ((27397-1)/3) [false,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (2 : ZMod 27397)^((27397-1)/761) ≠ 1 :=
      @power_ne_one 27397 2 ((27397-1)/761) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime761,h761,True.intro⟩

theorem prime28669 : Nat.Prime 28669 := by
  apply prime_of_checked 28669 6 [2,2,3,2389] (by decide +kernel)
  · exact @power_one 28669 6 (28669-1) [false,false,true,true,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 28669)^((28669-1)/2) ≠ 1 :=
      @power_ne_one 28669 6 ((28669-1)/2) [false,true,true,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 28669)^((28669-1)/3) ≠ 1 :=
      @power_ne_one 28669 6 ((28669-1)/3) [false,false,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2389 : (6 : ZMod 28669)^((28669-1)/2389) ≠ 1 :=
      @power_ne_one 28669 6 ((28669-1)/2389) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime2389,h2389,True.intro⟩

theorem prime30211 : Nat.Prime 30211 := by
  apply prime_of_checked 30211 2 [2,3,5,19,53] (by decide +kernel)
  · exact @power_one 30211 2 (30211-1) [false,true,false,false,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30211)^((30211-1)/2) ≠ 1 :=
      @power_ne_one 30211 2 ((30211-1)/2) [true,false,false,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 30211)^((30211-1)/3) ≠ 1 :=
      @power_ne_one 30211 2 ((30211-1)/3) [false,true,true,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 30211)^((30211-1)/5) ≠ 1 :=
      @power_ne_one 30211 2 ((30211-1)/5) [false,true,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 30211)^((30211-1)/19) ≠ 1 :=
      @power_ne_one 30211 2 ((30211-1)/19) [false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 30211)^((30211-1)/53) ≠ 1 :=
      @power_ne_one 30211 2 ((30211-1)/53) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19,h19,prime53,h53,True.intro⟩

theorem prime30389 : Nat.Prime 30389 := by
  apply prime_of_checked 30389 2 [2,2,71,107] (by decide +kernel)
  · exact @power_one 30389 2 (30389-1) [false,false,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30389)^((30389-1)/2) ≠ 1 :=
      @power_ne_one 30389 2 ((30389-1)/2) [false,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 30389)^((30389-1)/71) ≠ 1 :=
      @power_ne_one 30389 2 ((30389-1)/71) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 30389)^((30389-1)/107) ≠ 1 :=
      @power_ne_one 30389 2 ((30389-1)/107) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime71,h71,prime107,h107,True.intro⟩

theorem prime31121 : Nat.Prime 31121 := by
  apply prime_of_checked 31121 3 [2,2,2,2,5,389] (by decide +kernel)
  · exact @power_one 31121 3 (31121-1) [false,false,false,false,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 31121)^((31121-1)/2) ≠ 1 :=
      @power_ne_one 31121 3 ((31121-1)/2) [false,false,false,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 31121)^((31121-1)/5) ≠ 1 :=
      @power_ne_one 31121 3 ((31121-1)/5) [false,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h389 : (3 : ZMod 31121)^((31121-1)/389) ≠ 1 :=
      @power_ne_one 31121 3 ((31121-1)/389) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime389,h389,True.intro⟩

theorem prime32119 : Nat.Prime 32119 := by
  apply prime_of_checked 32119 3 [2,3,53,101] (by decide +kernel)
  · exact @power_one 32119 3 (32119-1) [false,true,true,false,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 32119)^((32119-1)/2) ≠ 1 :=
      @power_ne_one 32119 3 ((32119-1)/2) [true,true,false,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 32119)^((32119-1)/3) ≠ 1 :=
      @power_ne_one 32119 3 ((32119-1)/3) [false,true,false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 32119)^((32119-1)/53) ≠ 1 :=
      @power_ne_one 32119 3 ((32119-1)/53) [false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 32119)^((32119-1)/101) ≠ 1 :=
      @power_ne_one 32119 3 ((32119-1)/101) [false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime53,h53,prime101,h101,True.intro⟩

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

theorem prime33469 : Nat.Prime 33469 := by
  apply prime_of_checked 33469 2 [2,2,3,2789] (by decide +kernel)
  · exact @power_one 33469 2 (33469-1) [false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 33469)^((33469-1)/2) ≠ 1 :=
      @power_ne_one 33469 2 ((33469-1)/2) [false,true,true,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 33469)^((33469-1)/3) ≠ 1 :=
      @power_ne_one 33469 2 ((33469-1)/3) [false,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2789 : (2 : ZMod 33469)^((33469-1)/2789) ≠ 1 :=
      @power_ne_one 33469 2 ((33469-1)/2789) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime2789,h2789,True.intro⟩

theorem prime34231 : Nat.Prime 34231 := by
  apply prime_of_checked 34231 6 [2,3,5,7,163] (by decide +kernel)
  · exact @power_one 34231 6 (34231-1) [false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 34231)^((34231-1)/2) ≠ 1 :=
      @power_ne_one 34231 6 ((34231-1)/2) [true,true,false,true,true,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 34231)^((34231-1)/3) ≠ 1 :=
      @power_ne_one 34231 6 ((34231-1)/3) [false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 34231)^((34231-1)/5) ≠ 1 :=
      @power_ne_one 34231 6 ((34231-1)/5) [false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 34231)^((34231-1)/7) ≠ 1 :=
      @power_ne_one 34231 6 ((34231-1)/7) [false,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (6 : ZMod 34231)^((34231-1)/163) ≠ 1 :=
      @power_ne_one 34231 6 ((34231-1)/163) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime163,h163,True.intro⟩

theorem prime36527 : Nat.Prime 36527 := by
  apply prime_of_checked 36527 5 [2,7,2609] (by decide +kernel)
  · exact @power_one 36527 5 (36527-1) [false,true,true,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 36527)^((36527-1)/2) ≠ 1 :=
      @power_ne_one 36527 5 ((36527-1)/2) [true,true,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 36527)^((36527-1)/7) ≠ 1 :=
      @power_ne_one 36527 5 ((36527-1)/7) [false,true,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2609 : (5 : ZMod 36527)^((36527-1)/2609) ≠ 1 :=
      @power_ne_one 36527 5 ((36527-1)/2609) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime2609,h2609,True.intro⟩

theorem prime36901 : Nat.Prime 36901 := by
  apply prime_of_checked 36901 2 [2,2,3,3,5,5,41] (by decide +kernel)
  · exact @power_one 36901 2 (36901-1) [false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 36901)^((36901-1)/2) ≠ 1 :=
      @power_ne_one 36901 2 ((36901-1)/2) [false,true,false,false,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 36901)^((36901-1)/3) ≠ 1 :=
      @power_ne_one 36901 2 ((36901-1)/3) [false,false,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 36901)^((36901-1)/5) ≠ 1 :=
      @power_ne_one 36901 2 ((36901-1)/5) [false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 36901)^((36901-1)/41) ≠ 1 :=
      @power_ne_one 36901 2 ((36901-1)/41) [false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime41,h41,True.intro⟩

theorem prime39419 : Nat.Prime 39419 := by
  apply prime_of_checked 39419 2 [2,19709] (by decide +kernel)
  · exact @power_one 39419 2 (39419-1) [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 39419)^((39419-1)/2) ≠ 1 :=
      @power_ne_one 39419 2 ((39419-1)/2) [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19709 : (2 : ZMod 39419)^((39419-1)/19709) ≠ 1 :=
      @power_ne_one 39419 2 ((39419-1)/19709) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19709,h19709,True.intro⟩

theorem prime40787 : Nat.Prime 40787 := by
  apply prime_of_checked 40787 2 [2,20393] (by decide +kernel)
  · exact @power_one 40787 2 (40787-1) [false,true,false,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 40787)^((40787-1)/2) ≠ 1 :=
      @power_ne_one 40787 2 ((40787-1)/2) [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20393 : (2 : ZMod 40787)^((40787-1)/20393) ≠ 1 :=
      @power_ne_one 40787 2 ((40787-1)/20393) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime20393,h20393,True.intro⟩

theorem prime41651 : Nat.Prime 41651 := by
  apply prime_of_checked 41651 2 [2,5,5,7,7,17] (by decide +kernel)
  · exact @power_one 41651 2 (41651-1) [false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 41651)^((41651-1)/2) ≠ 1 :=
      @power_ne_one 41651 2 ((41651-1)/2) [true,false,false,true,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 41651)^((41651-1)/5) ≠ 1 :=
      @power_ne_one 41651 2 ((41651-1)/5) [false,true,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 41651)^((41651-1)/7) ≠ 1 :=
      @power_ne_one 41651 2 ((41651-1)/7) [false,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 41651)^((41651-1)/17) ≠ 1 :=
      @power_ne_one 41651 2 ((41651-1)/17) [false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime7,h7,prime17,h17,True.intro⟩

theorem prime45641 : Nat.Prime 45641 := by
  apply prime_of_checked 45641 11 [2,2,2,5,7,163] (by decide +kernel)
  · exact @power_one 45641 11 (45641-1) [false,false,false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 45641)^((45641-1)/2) ≠ 1 :=
      @power_ne_one 45641 11 ((45641-1)/2) [false,false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 45641)^((45641-1)/5) ≠ 1 :=
      @power_ne_one 45641 11 ((45641-1)/5) [false,false,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 45641)^((45641-1)/7) ≠ 1 :=
      @power_ne_one 45641 11 ((45641-1)/7) [false,false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (11 : ZMod 45641)^((45641-1)/163) ≠ 1 :=
      @power_ne_one 45641 11 ((45641-1)/163) [false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime163,h163,True.intro⟩

theorem prime46687 : Nat.Prime 46687 := by
  apply prime_of_checked 46687 3 [2,3,31,251] (by decide +kernel)
  · exact @power_one 46687 3 (46687-1) [false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 46687)^((46687-1)/2) ≠ 1 :=
      @power_ne_one 46687 3 ((46687-1)/2) [true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 46687)^((46687-1)/3) ≠ 1 :=
      @power_ne_one 46687 3 ((46687-1)/3) [false,true,false,true,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 46687)^((46687-1)/31) ≠ 1 :=
      @power_ne_one 46687 3 ((46687-1)/31) [false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (3 : ZMod 46687)^((46687-1)/251) ≠ 1 :=
      @power_ne_one 46687 3 ((46687-1)/251) [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime31,h31,prime251,h251,True.intro⟩

theorem prime46723 : Nat.Prime 46723 := by
  apply prime_of_checked 46723 2 [2,3,13,599] (by decide +kernel)
  · exact @power_one 46723 2 (46723-1) [false,true,false,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 46723)^((46723-1)/2) ≠ 1 :=
      @power_ne_one 46723 2 ((46723-1)/2) [true,false,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 46723)^((46723-1)/3) ≠ 1 :=
      @power_ne_one 46723 2 ((46723-1)/3) [false,true,true,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 46723)^((46723-1)/13) ≠ 1 :=
      @power_ne_one 46723 2 ((46723-1)/13) [false,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h599 : (2 : ZMod 46723)^((46723-1)/599) ≠ 1 :=
      @power_ne_one 46723 2 ((46723-1)/599) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime599,h599,True.intro⟩

theorem prime51973 : Nat.Prime 51973 := by
  apply prime_of_checked 51973 2 [2,2,3,61,71] (by decide +kernel)
  · exact @power_one 51973 2 (51973-1) [false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 51973)^((51973-1)/2) ≠ 1 :=
      @power_ne_one 51973 2 ((51973-1)/2) [false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 51973)^((51973-1)/3) ≠ 1 :=
      @power_ne_one 51973 2 ((51973-1)/3) [false,false,true,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 51973)^((51973-1)/61) ≠ 1 :=
      @power_ne_one 51973 2 ((51973-1)/61) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 51973)^((51973-1)/71) ≠ 1 :=
      @power_ne_one 51973 2 ((51973-1)/71) [false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime61,h61,prime71,h71,True.intro⟩

theorem prime58111 : Nat.Prime 58111 := by
  apply prime_of_checked 58111 12 [2,3,5,13,149] (by decide +kernel)
  · exact @power_one 58111 12 (58111-1) [false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 58111)^((58111-1)/2) ≠ 1 :=
      @power_ne_one 58111 12 ((58111-1)/2) [true,true,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 58111)^((58111-1)/3) ≠ 1 :=
      @power_ne_one 58111 12 ((58111-1)/3) [false,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 58111)^((58111-1)/5) ≠ 1 :=
      @power_ne_one 58111 12 ((58111-1)/5) [false,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (12 : ZMod 58111)^((58111-1)/13) ≠ 1 :=
      @power_ne_one 58111 12 ((58111-1)/13) [false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (12 : ZMod 58111)^((58111-1)/149) ≠ 1 :=
      @power_ne_one 58111 12 ((58111-1)/149) [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime13,h13,prime149,h149,True.intro⟩

theorem prime62971 : Nat.Prime 62971 := by
  apply prime_of_checked 62971 10 [2,3,5,2099] (by decide +kernel)
  · exact @power_one 62971 10 (62971-1) [false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 62971)^((62971-1)/2) ≠ 1 :=
      @power_ne_one 62971 10 ((62971-1)/2) [true,false,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 62971)^((62971-1)/3) ≠ 1 :=
      @power_ne_one 62971 10 ((62971-1)/3) [false,true,true,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 62971)^((62971-1)/5) ≠ 1 :=
      @power_ne_one 62971 10 ((62971-1)/5) [false,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2099 : (10 : ZMod 62971)^((62971-1)/2099) ≠ 1 :=
      @power_ne_one 62971 10 ((62971-1)/2099) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime2099,h2099,True.intro⟩

theorem prime66089 : Nat.Prime 66089 := by
  apply prime_of_checked 66089 3 [2,2,2,11,751] (by decide +kernel)
  · exact @power_one 66089 3 (66089-1) [false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 66089)^((66089-1)/2) ≠ 1 :=
      @power_ne_one 66089 3 ((66089-1)/2) [false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 66089)^((66089-1)/11) ≠ 1 :=
      @power_ne_one 66089 3 ((66089-1)/11) [false,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (3 : ZMod 66089)^((66089-1)/751) ≠ 1 :=
      @power_ne_one 66089 3 ((66089-1)/751) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime751,h751,True.intro⟩

theorem prime67943 : Nat.Prime 67943 := by
  apply prime_of_checked 67943 5 [2,7,23,211] (by decide +kernel)
  · exact @power_one 67943 5 (67943-1) [false,true,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 67943)^((67943-1)/2) ≠ 1 :=
      @power_ne_one 67943 5 ((67943-1)/2) [true,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 67943)^((67943-1)/7) ≠ 1 :=
      @power_ne_one 67943 5 ((67943-1)/7) [false,true,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 67943)^((67943-1)/23) ≠ 1 :=
      @power_ne_one 67943 5 ((67943-1)/23) [false,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (5 : ZMod 67943)^((67943-1)/211) ≠ 1 :=
      @power_ne_one 67943 5 ((67943-1)/211) [false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime23,h23,prime211,h211,True.intro⟩

theorem prime68897 : Nat.Prime 68897 := by
  apply prime_of_checked 68897 3 [2,2,2,2,2,2153] (by decide +kernel)
  · exact @power_one 68897 3 (68897-1) [false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 68897)^((68897-1)/2) ≠ 1 :=
      @power_ne_one 68897 3 ((68897-1)/2) [false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2153 : (3 : ZMod 68897)^((68897-1)/2153) ≠ 1 :=
      @power_ne_one 68897 3 ((68897-1)/2153) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2153,h2153,True.intro⟩

theorem prime72533 : Nat.Prime 72533 := by
  apply prime_of_checked 72533 2 [2,2,18133] (by decide +kernel)
  · exact @power_one 72533 2 (72533-1) [false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 72533)^((72533-1)/2) ≠ 1 :=
      @power_ne_one 72533 2 ((72533-1)/2) [false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18133 : (2 : ZMod 72533)^((72533-1)/18133) ≠ 1 :=
      @power_ne_one 72533 2 ((72533-1)/18133) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime18133,h18133,True.intro⟩

end A154258.ThreePrime316853
