import Mathlib
import SharpPrime05

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p3023 : Nat.Prime 3023 := by
  apply A154258.KernelPratt.prime_of_checked 3023 5 [2,1511] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3023 5 (3023-1) [false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3023) ^ ((3023-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3023 5 ((3023-1)/2) [true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (5 : ZMod 3023) ^ ((3023-1)/1511) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3023 5 ((3023-1)/1511) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p1511,h1511,True.intro⟩

theorem p3119 : Nat.Prime 3119 := by
  apply A154258.KernelPratt.prime_of_checked 3119 7 [2,1559] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3119 7 (3119-1) [false,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3119) ^ ((3119-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3119 7 ((3119-1)/2) [true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1559 : (7 : ZMod 3119) ^ ((3119-1)/1559) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3119 7 ((3119-1)/1559) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p1559,h1559,True.intro⟩

theorem p3299 : Nat.Prime 3299 := by
  apply A154258.KernelPratt.prime_of_checked 3299 2 [2,17,97] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3299 2 (3299-1) [false,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3299) ^ ((3299-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3299 2 ((3299-1)/2) [true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3299) ^ ((3299-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3299 2 ((3299-1)/17) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 3299) ^ ((3299-1)/97) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3299 2 ((3299-1)/97) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p17,h17,p97,h97,True.intro⟩

theorem p3413 : Nat.Prime 3413 := by
  apply A154258.KernelPratt.prime_of_checked 3413 2 [2,2,853] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3413 2 (3413-1) [false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3413) ^ ((3413-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3413 2 ((3413-1)/2) [false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (2 : ZMod 3413) ^ ((3413-1)/853) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3413 2 ((3413-1)/853) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p853,h853,True.intro⟩

theorem p3517 : Nat.Prime 3517 := by
  apply A154258.KernelPratt.prime_of_checked 3517 2 [2,2,3,293] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3517 2 (3517-1) [false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3517) ^ ((3517-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3517 2 ((3517-1)/2) [false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3517) ^ ((3517-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3517 2 ((3517-1)/3) [false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 3517) ^ ((3517-1)/293) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3517 2 ((3517-1)/293) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p293,h293,True.intro⟩

theorem p3541 : Nat.Prime 3541 := by
  apply A154258.KernelPratt.prime_of_checked 3541 7 [2,2,3,5,59] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3541 7 (3541-1) [false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3541) ^ ((3541-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3541 7 ((3541-1)/2) [false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3541) ^ ((3541-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3541 7 ((3541-1)/3) [false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 3541) ^ ((3541-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3541 7 ((3541-1)/5) [false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 3541) ^ ((3541-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3541 7 ((3541-1)/59) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p59,h59,True.intro⟩

theorem p3671 : Nat.Prime 3671 := by
  apply A154258.KernelPratt.prime_of_checked 3671 13 [2,5,367] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3671 13 (3671-1) [false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 3671) ^ ((3671-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3671 13 ((3671-1)/2) [true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 3671) ^ ((3671-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3671 13 ((3671-1)/5) [false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (13 : ZMod 3671) ^ ((3671-1)/367) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3671 13 ((3671-1)/367) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p367,h367,True.intro⟩

theorem p3917 : Nat.Prime 3917 := by
  apply A154258.KernelPratt.prime_of_checked 3917 2 [2,2,11,89] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3917 2 (3917-1) [false,false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3917) ^ ((3917-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3917 2 ((3917-1)/2) [false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3917) ^ ((3917-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3917 2 ((3917-1)/11) [false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 3917) ^ ((3917-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3917 2 ((3917-1)/89) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p89,h89,True.intro⟩

theorem p4967 : Nat.Prime 4967 := by
  apply A154258.KernelPratt.prime_of_checked 4967 5 [2,13,191] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 4967 5 (4967-1) [false,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4967) ^ ((4967-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4967 5 ((4967-1)/2) [true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 4967) ^ ((4967-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4967 5 ((4967-1)/13) [false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (5 : ZMod 4967) ^ ((4967-1)/191) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4967 5 ((4967-1)/191) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p13,h13,p191,h191,True.intro⟩

theorem p4999 : Nat.Prime 4999 := by
  apply A154258.KernelPratt.prime_of_checked 4999 3 [2,3,7,7,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 4999 3 (4999-1) [false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4999) ^ ((4999-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4999 3 ((4999-1)/2) [true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4999) ^ ((4999-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4999 3 ((4999-1)/3) [false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4999) ^ ((4999-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4999 3 ((4999-1)/7) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 4999) ^ ((4999-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4999 3 ((4999-1)/17) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p7,h7,p7,h7,p17,h17,True.intro⟩

theorem p5101 : Nat.Prime 5101 := by
  apply A154258.KernelPratt.prime_of_checked 5101 6 [2,2,3,5,5,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5101 6 (5101-1) [false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5101) ^ ((5101-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5101 6 ((5101-1)/2) [false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5101) ^ ((5101-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5101 6 ((5101-1)/3) [false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 5101) ^ ((5101-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5101 6 ((5101-1)/5) [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 5101) ^ ((5101-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5101 6 ((5101-1)/17) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p5,h5,p17,h17,True.intro⟩

theorem p5231 : Nat.Prime 5231 := by
  apply A154258.KernelPratt.prime_of_checked 5231 7 [2,5,523] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5231 7 (5231-1) [false,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5231) ^ ((5231-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5231 7 ((5231-1)/2) [true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5231) ^ ((5231-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5231 7 ((5231-1)/5) [false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h523 : (7 : ZMod 5231) ^ ((5231-1)/523) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5231 7 ((5231-1)/523) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p523,h523,True.intro⟩

theorem p5333 : Nat.Prime 5333 := by
  apply A154258.KernelPratt.prime_of_checked 5333 2 [2,2,31,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5333 2 (5333-1) [false,false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5333) ^ ((5333-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5333 2 ((5333-1)/2) [false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 5333) ^ ((5333-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5333 2 ((5333-1)/31) [false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 5333) ^ ((5333-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5333 2 ((5333-1)/43) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p31,h31,p43,h43,True.intro⟩

theorem p6047 : Nat.Prime 6047 := by
  apply A154258.KernelPratt.prime_of_checked 6047 5 [2,3023] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6047 5 (6047-1) [false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6047) ^ ((6047-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6047 5 ((6047-1)/2) [true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3023 : (5 : ZMod 6047) ^ ((6047-1)/3023) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6047 5 ((6047-1)/3023) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3023,h3023,True.intro⟩

theorem p6067 : Nat.Prime 6067 := by
  apply A154258.KernelPratt.prime_of_checked 6067 2 [2,3,3,337] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6067 2 (6067-1) [false,true,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6067) ^ ((6067-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6067 2 ((6067-1)/2) [true,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6067) ^ ((6067-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6067 2 ((6067-1)/3) [false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 6067) ^ ((6067-1)/337) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6067 2 ((6067-1)/337) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p337,h337,True.intro⟩

end A154258.SharpPrimes
