import Mathlib
import SharpPrime04

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p1279 : Nat.Prime 1279 := by
  apply A154258.KernelPratt.prime_of_checked 1279 3 [2,3,3,71] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1279 3 (1279-1) [false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1279) ^ ((1279-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1279 3 ((1279-1)/2) [true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1279) ^ ((1279-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1279 3 ((1279-1)/3) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 1279) ^ ((1279-1)/71) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1279 3 ((1279-1)/71) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p71,h71,True.intro⟩

theorem p1297 : Nat.Prime 1297 := by
  apply A154258.KernelPratt.prime_of_checked 1297 10 [2,2,2,2,3,3,3,3] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1297 10 (1297-1) [false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1297) ^ ((1297-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1297 10 ((1297-1)/2) [false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1297) ^ ((1297-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1297 10 ((1297-1)/3) [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p3,h3,p3,h3,p3,h3,True.intro⟩

theorem p1409 : Nat.Prime 1409 := by
  apply A154258.KernelPratt.prime_of_checked 1409 3 [2,2,2,2,2,2,2,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1409 3 (1409-1) [false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1409) ^ ((1409-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1409 3 ((1409-1)/2) [false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1409) ^ ((1409-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1409 3 ((1409-1)/11) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p11,h11,True.intro⟩

theorem p1511 : Nat.Prime 1511 := by
  apply A154258.KernelPratt.prime_of_checked 1511 11 [2,5,151] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1511 11 (1511-1) [false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1511) ^ ((1511-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1511 11 ((1511-1)/2) [true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1511) ^ ((1511-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1511 11 ((1511-1)/5) [false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (11 : ZMod 1511) ^ ((1511-1)/151) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1511 11 ((1511-1)/151) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p151,h151,True.intro⟩

theorem p1549 : Nat.Prime 1549 := by
  apply A154258.KernelPratt.prime_of_checked 1549 2 [2,2,3,3,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1549 2 (1549-1) [false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1549) ^ ((1549-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1549 2 ((1549-1)/2) [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1549) ^ ((1549-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1549 2 ((1549-1)/3) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1549) ^ ((1549-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1549 2 ((1549-1)/43) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p3,h3,p43,h43,True.intro⟩

theorem p1559 : Nat.Prime 1559 := by
  apply A154258.KernelPratt.prime_of_checked 1559 19 [2,19,41] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1559 19 (1559-1) [false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 1559) ^ ((1559-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1559 19 ((1559-1)/2) [true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (19 : ZMod 1559) ^ ((1559-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1559 19 ((1559-1)/19) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (19 : ZMod 1559) ^ ((1559-1)/41) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1559 19 ((1559-1)/41) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p19,h19,p41,h41,True.intro⟩

theorem p1741 : Nat.Prime 1741 := by
  apply A154258.KernelPratt.prime_of_checked 1741 2 [2,2,3,5,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1741 2 (1741-1) [false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1741) ^ ((1741-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1741 2 ((1741-1)/2) [false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1741) ^ ((1741-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1741 2 ((1741-1)/3) [false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1741) ^ ((1741-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1741 2 ((1741-1)/5) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1741) ^ ((1741-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1741 2 ((1741-1)/29) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p29,h29,True.intro⟩

theorem p1867 : Nat.Prime 1867 := by
  apply A154258.KernelPratt.prime_of_checked 1867 2 [2,3,311] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1867 2 (1867-1) [false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1867) ^ ((1867-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1867 2 ((1867-1)/2) [true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1867) ^ ((1867-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1867 2 ((1867-1)/3) [false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 1867) ^ ((1867-1)/311) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1867 2 ((1867-1)/311) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p311,h311,True.intro⟩

theorem p1973 : Nat.Prime 1973 := by
  apply A154258.KernelPratt.prime_of_checked 1973 2 [2,2,17,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1973 2 (1973-1) [false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1973) ^ ((1973-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1973 2 ((1973-1)/2) [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1973) ^ ((1973-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1973 2 ((1973-1)/17) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1973) ^ ((1973-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1973 2 ((1973-1)/29) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p17,h17,p29,h29,True.intro⟩

theorem p2027 : Nat.Prime 2027 := by
  apply A154258.KernelPratt.prime_of_checked 2027 2 [2,1013] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2027 2 (2027-1) [false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2027) ^ ((2027-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2027 2 ((2027-1)/2) [true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1013 : (2 : ZMod 2027) ^ ((2027-1)/1013) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2027 2 ((2027-1)/1013) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p1013,h1013,True.intro⟩

theorem p2339 : Nat.Prime 2339 := by
  apply A154258.KernelPratt.prime_of_checked 2339 2 [2,7,167] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2339 2 (2339-1) [false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2339) ^ ((2339-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2339 2 ((2339-1)/2) [true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2339) ^ ((2339-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2339 2 ((2339-1)/7) [false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 2339) ^ ((2339-1)/167) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2339 2 ((2339-1)/167) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p167,h167,True.intro⟩

theorem p2383 : Nat.Prime 2383 := by
  apply A154258.KernelPratt.prime_of_checked 2383 5 [2,3,397] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2383 5 (2383-1) [false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2383) ^ ((2383-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2383 5 ((2383-1)/2) [true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2383) ^ ((2383-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2383 5 ((2383-1)/3) [false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (5 : ZMod 2383) ^ ((2383-1)/397) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2383 5 ((2383-1)/397) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p397,h397,True.intro⟩

theorem p2473 : Nat.Prime 2473 := by
  apply A154258.KernelPratt.prime_of_checked 2473 5 [2,2,2,3,103] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2473 5 (2473-1) [false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2473) ^ ((2473-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2473 5 ((2473-1)/2) [false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2473) ^ ((2473-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2473 5 ((2473-1)/3) [false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 2473) ^ ((2473-1)/103) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2473 5 ((2473-1)/103) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p103,h103,True.intro⟩

theorem p2671 : Nat.Prime 2671 := by
  apply A154258.KernelPratt.prime_of_checked 2671 7 [2,3,5,89] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2671 7 (2671-1) [false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2671) ^ ((2671-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2671 7 ((2671-1)/2) [true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2671) ^ ((2671-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2671 7 ((2671-1)/3) [false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2671) ^ ((2671-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2671 7 ((2671-1)/5) [false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (7 : ZMod 2671) ^ ((2671-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2671 7 ((2671-1)/89) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p89,h89,True.intro⟩

theorem p2777 : Nat.Prime 2777 := by
  apply A154258.KernelPratt.prime_of_checked 2777 3 [2,2,2,347] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2777 3 (2777-1) [false,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2777) ^ ((2777-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2777 3 ((2777-1)/2) [false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (3 : ZMod 2777) ^ ((2777-1)/347) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2777 3 ((2777-1)/347) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p347,h347,True.intro⟩

end A154258.SharpPrimes
