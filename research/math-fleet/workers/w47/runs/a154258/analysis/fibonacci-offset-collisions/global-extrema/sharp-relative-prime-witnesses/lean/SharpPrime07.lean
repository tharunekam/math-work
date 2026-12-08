import Mathlib
import SharpPrime06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p6221 : Nat.Prime 6221 := by
  apply A154258.KernelPratt.prime_of_checked 6221 3 [2,2,5,311] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6221 3 (6221-1) [false,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6221) ^ ((6221-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6221 3 ((6221-1)/2) [false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 6221) ^ ((6221-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6221 3 ((6221-1)/5) [false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (3 : ZMod 6221) ^ ((6221-1)/311) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6221 3 ((6221-1)/311) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p311,h311,True.intro⟩

theorem p6827 : Nat.Prime 6827 := by
  apply A154258.KernelPratt.prime_of_checked 6827 2 [2,3413] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6827 2 (6827-1) [false,true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6827) ^ ((6827-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6827 2 ((6827-1)/2) [true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3413 : (2 : ZMod 6827) ^ ((6827-1)/3413) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6827 2 ((6827-1)/3413) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3413,h3413,True.intro⟩

theorem p7103 : Nat.Prime 7103 := by
  apply A154258.KernelPratt.prime_of_checked 7103 5 [2,53,67] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7103 5 (7103-1) [false,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7103) ^ ((7103-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7103 5 ((7103-1)/2) [true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 7103) ^ ((7103-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7103 5 ((7103-1)/53) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 7103) ^ ((7103-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7103 5 ((7103-1)/67) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p53,h53,p67,h67,True.intro⟩

theorem p7321 : Nat.Prime 7321 := by
  apply A154258.KernelPratt.prime_of_checked 7321 7 [2,2,2,3,5,61] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7321 7 (7321-1) [false,false,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 7321) ^ ((7321-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7321 7 ((7321-1)/2) [false,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 7321) ^ ((7321-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7321 7 ((7321-1)/3) [false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 7321) ^ ((7321-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7321 7 ((7321-1)/5) [false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (7 : ZMod 7321) ^ ((7321-1)/61) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7321 7 ((7321-1)/61) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p5,h5,p61,h61,True.intro⟩

theorem p7349 : Nat.Prime 7349 := by
  apply A154258.KernelPratt.prime_of_checked 7349 2 [2,2,11,167] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7349 2 (7349-1) [false,false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7349) ^ ((7349-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7349 2 ((7349-1)/2) [false,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 7349) ^ ((7349-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7349 2 ((7349-1)/11) [false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 7349) ^ ((7349-1)/167) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7349 2 ((7349-1)/167) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p167,h167,True.intro⟩

theorem p7481 : Nat.Prime 7481 := by
  apply A154258.KernelPratt.prime_of_checked 7481 6 [2,2,2,5,11,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7481 6 (7481-1) [false,false,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 7481) ^ ((7481-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7481 6 ((7481-1)/2) [false,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 7481) ^ ((7481-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7481 6 ((7481-1)/5) [false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 7481) ^ ((7481-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7481 6 ((7481-1)/11) [false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 7481) ^ ((7481-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7481 6 ((7481-1)/17) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p5,h5,p11,h11,p17,h17,True.intro⟩

theorem p7867 : Nat.Prime 7867 := by
  apply A154258.KernelPratt.prime_of_checked 7867 3 [2,3,3,19,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7867 3 (7867-1) [false,true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7867) ^ ((7867-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7867 3 ((7867-1)/2) [true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 7867) ^ ((7867-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7867 3 ((7867-1)/3) [false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 7867) ^ ((7867-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7867 3 ((7867-1)/19) [false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 7867) ^ ((7867-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7867 3 ((7867-1)/23) [false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p19,h19,p23,h23,True.intro⟩

theorem p8369 : Nat.Prime 8369 := by
  apply A154258.KernelPratt.prime_of_checked 8369 3 [2,2,2,2,523] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8369 3 (8369-1) [false,false,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8369) ^ ((8369-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8369 3 ((8369-1)/2) [false,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h523 : (3 : ZMod 8369) ^ ((8369-1)/523) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8369 3 ((8369-1)/523) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p523,h523,True.intro⟩

theorem p8513 : Nat.Prime 8513 := by
  apply A154258.KernelPratt.prime_of_checked 8513 5 [2,2,2,2,2,2,7,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8513 5 (8513-1) [false,false,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8513) ^ ((8513-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8513 5 ((8513-1)/2) [false,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 8513) ^ ((8513-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8513 5 ((8513-1)/7) [false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 8513) ^ ((8513-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8513 5 ((8513-1)/19) [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p7,h7,p19,h19,True.intro⟩

theorem p8681 : Nat.Prime 8681 := by
  apply A154258.KernelPratt.prime_of_checked 8681 15 [2,2,2,5,7,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8681 15 (8681-1) [false,false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 8681) ^ ((8681-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8681 15 ((8681-1)/2) [false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 8681) ^ ((8681-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8681 15 ((8681-1)/5) [false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 8681) ^ ((8681-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8681 15 ((8681-1)/7) [false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (15 : ZMod 8681) ^ ((8681-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8681 15 ((8681-1)/31) [false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p5,h5,p7,h7,p31,h31,True.intro⟩

theorem p10289 : Nat.Prime 10289 := by
  apply A154258.KernelPratt.prime_of_checked 10289 3 [2,2,2,2,643] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 10289 3 (10289-1) [false,false,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10289) ^ ((10289-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10289 3 ((10289-1)/2) [false,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (3 : ZMod 10289) ^ ((10289-1)/643) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10289 3 ((10289-1)/643) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p643,h643,True.intro⟩

theorem p10463 : Nat.Prime 10463 := by
  apply A154258.KernelPratt.prime_of_checked 10463 5 [2,5231] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 10463 5 (10463-1) [false,true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 10463) ^ ((10463-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10463 5 ((10463-1)/2) [true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5231 : (5 : ZMod 10463) ^ ((10463-1)/5231) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10463 5 ((10463-1)/5231) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5231,h5231,True.intro⟩

theorem p12329 : Nat.Prime 12329 := by
  apply A154258.KernelPratt.prime_of_checked 12329 3 [2,2,2,23,67] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12329 3 (12329-1) [false,false,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12329) ^ ((12329-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12329 3 ((12329-1)/2) [false,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 12329) ^ ((12329-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12329 3 ((12329-1)/23) [false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 12329) ^ ((12329-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12329 3 ((12329-1)/67) [false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p23,h23,p67,h67,True.intro⟩

theorem p12641 : Nat.Prime 12641 := by
  apply A154258.KernelPratt.prime_of_checked 12641 3 [2,2,2,2,2,5,79] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12641 3 (12641-1) [false,false,false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12641) ^ ((12641-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12641 3 ((12641-1)/2) [false,false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 12641) ^ ((12641-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12641 3 ((12641-1)/5) [false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 12641) ^ ((12641-1)/79) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12641 3 ((12641-1)/79) [false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,p79,h79,True.intro⟩

theorem p12907 : Nat.Prime 12907 := by
  apply A154258.KernelPratt.prime_of_checked 12907 2 [2,3,3,3,239] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12907 2 (12907-1) [false,true,false,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12907) ^ ((12907-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12907 2 ((12907-1)/2) [true,false,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12907) ^ ((12907-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12907 2 ((12907-1)/3) [false,true,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 12907) ^ ((12907-1)/239) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12907 2 ((12907-1)/239) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p3,h3,p239,h239,True.intro⟩

end A154258.SharpPrimes
