import Mathlib
import SharpPrime02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p347 : Nat.Prime 347 := by
  apply A154258.KernelPratt.prime_of_checked 347 2 [2,173] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 347 2 (347-1) [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 347) ^ ((347-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 347 2 ((347-1)/2) [true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 347) ^ ((347-1)/173) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 347 2 ((347-1)/173) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p173,h173,True.intro⟩

theorem p349 : Nat.Prime 349 := by
  apply A154258.KernelPratt.prime_of_checked 349 2 [2,2,3,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 349 2 (349-1) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 349) ^ ((349-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 349 2 ((349-1)/2) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 349) ^ ((349-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 349 2 ((349-1)/3) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 349) ^ ((349-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 349 2 ((349-1)/29) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p29,h29,True.intro⟩

theorem p353 : Nat.Prime 353 := by
  apply A154258.KernelPratt.prime_of_checked 353 3 [2,2,2,2,2,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 353 3 (353-1) [false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 353) ^ ((353-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 353 3 ((353-1)/2) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 353) ^ ((353-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 353 3 ((353-1)/11) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p11,h11,True.intro⟩

theorem p367 : Nat.Prime 367 := by
  apply A154258.KernelPratt.prime_of_checked 367 6 [2,3,61] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367 6 (367-1) [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 367) ^ ((367-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367 6 ((367-1)/2) [true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 367) ^ ((367-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367 6 ((367-1)/3) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 367) ^ ((367-1)/61) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367 6 ((367-1)/61) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p61,h61,True.intro⟩

theorem p379 : Nat.Prime 379 := by
  apply A154258.KernelPratt.prime_of_checked 379 2 [2,3,3,3,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 379 2 (379-1) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 379) ^ ((379-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 379 2 ((379-1)/2) [true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 379) ^ ((379-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 379 2 ((379-1)/3) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 379) ^ ((379-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 379 2 ((379-1)/7) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p3,h3,p7,h7,True.intro⟩

theorem p397 : Nat.Prime 397 := by
  apply A154258.KernelPratt.prime_of_checked 397 5 [2,2,3,3,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 397 5 (397-1) [false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 397) ^ ((397-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 397 5 ((397-1)/2) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 397) ^ ((397-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 397 5 ((397-1)/3) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 397) ^ ((397-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 397 5 ((397-1)/11) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p3,h3,p11,h11,True.intro⟩

theorem p409 : Nat.Prime 409 := by
  apply A154258.KernelPratt.prime_of_checked 409 21 [2,2,2,3,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 409 21 (409-1) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (21 : ZMod 409) ^ ((409-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 409 21 ((409-1)/2) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 409) ^ ((409-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 409 21 ((409-1)/3) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (21 : ZMod 409) ^ ((409-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 409 21 ((409-1)/17) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p17,h17,True.intro⟩

theorem p431 : Nat.Prime 431 := by
  apply A154258.KernelPratt.prime_of_checked 431 7 [2,5,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 431 7 (431-1) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 431) ^ ((431-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 431 7 ((431-1)/2) [true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 431) ^ ((431-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 431 7 ((431-1)/5) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 431) ^ ((431-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 431 7 ((431-1)/43) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p43,h43,True.intro⟩

theorem p439 : Nat.Prime 439 := by
  apply A154258.KernelPratt.prime_of_checked 439 15 [2,3,73] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 439 15 (439-1) [false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 439) ^ ((439-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 439 15 ((439-1)/2) [true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 439) ^ ((439-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 439 15 ((439-1)/3) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (15 : ZMod 439) ^ ((439-1)/73) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 439 15 ((439-1)/73) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p73,h73,True.intro⟩

theorem p461 : Nat.Prime 461 := by
  apply A154258.KernelPratt.prime_of_checked 461 2 [2,2,5,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 461 2 (461-1) [false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 461) ^ ((461-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 461 2 ((461-1)/2) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 461) ^ ((461-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 461 2 ((461-1)/5) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 461) ^ ((461-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 461 2 ((461-1)/23) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p23,h23,True.intro⟩

theorem p499 : Nat.Prime 499 := by
  apply A154258.KernelPratt.prime_of_checked 499 7 [2,3,83] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 499 7 (499-1) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 499) ^ ((499-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 499 7 ((499-1)/2) [true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 499) ^ ((499-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 499 7 ((499-1)/3) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 499) ^ ((499-1)/83) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 499 7 ((499-1)/83) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p83,h83,True.intro⟩

theorem p503 : Nat.Prime 503 := by
  apply A154258.KernelPratt.prime_of_checked 503 5 [2,251] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 503 5 (503-1) [false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 503) ^ ((503-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 503 5 ((503-1)/2) [true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (5 : ZMod 503) ^ ((503-1)/251) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 503 5 ((503-1)/251) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p251,h251,True.intro⟩

theorem p509 : Nat.Prime 509 := by
  apply A154258.KernelPratt.prime_of_checked 509 2 [2,2,127] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 509 2 (509-1) [false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 509) ^ ((509-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 509 2 ((509-1)/2) [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 509) ^ ((509-1)/127) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 509 2 ((509-1)/127) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p127,h127,True.intro⟩

theorem p523 : Nat.Prime 523 := by
  apply A154258.KernelPratt.prime_of_checked 523 2 [2,3,3,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 523 2 (523-1) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 523) ^ ((523-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 523 2 ((523-1)/2) [true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 523) ^ ((523-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 523 2 ((523-1)/3) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 523) ^ ((523-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 523 2 ((523-1)/29) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p29,h29,True.intro⟩

theorem p563 : Nat.Prime 563 := by
  apply A154258.KernelPratt.prime_of_checked 563 2 [2,281] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 563 2 (563-1) [false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 563) ^ ((563-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 563 2 ((563-1)/2) [true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 563) ^ ((563-1)/281) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 563 2 ((563-1)/281) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p281,h281,True.intro⟩

end A154258.SharpPrimes
