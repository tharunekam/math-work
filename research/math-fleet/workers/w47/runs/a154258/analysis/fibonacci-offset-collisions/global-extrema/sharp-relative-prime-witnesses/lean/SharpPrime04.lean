import Mathlib
import SharpPrime03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p571 : Nat.Prime 571 := by
  apply A154258.KernelPratt.prime_of_checked 571 3 [2,3,5,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 571 3 (571-1) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 571) ^ ((571-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 571 3 ((571-1)/2) [true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 571) ^ ((571-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 571 3 ((571-1)/3) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 571) ^ ((571-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 571 3 ((571-1)/5) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 571) ^ ((571-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 571 3 ((571-1)/19) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p19,h19,True.intro⟩

theorem p631 : Nat.Prime 631 := by
  apply A154258.KernelPratt.prime_of_checked 631 3 [2,3,3,5,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 631 3 (631-1) [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 631) ^ ((631-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 631 3 ((631-1)/2) [true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 631) ^ ((631-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 631 3 ((631-1)/3) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 631) ^ ((631-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 631 3 ((631-1)/5) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 631) ^ ((631-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 631 3 ((631-1)/7) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p5,h5,p7,h7,True.intro⟩

theorem p643 : Nat.Prime 643 := by
  apply A154258.KernelPratt.prime_of_checked 643 11 [2,3,107] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 643 11 (643-1) [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 643) ^ ((643-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 643 11 ((643-1)/2) [true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 643) ^ ((643-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 643 11 ((643-1)/3) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 643) ^ ((643-1)/107) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 643 11 ((643-1)/107) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p107,h107,True.intro⟩

theorem p683 : Nat.Prime 683 := by
  apply A154258.KernelPratt.prime_of_checked 683 5 [2,11,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 683 5 (683-1) [false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 683) ^ ((683-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 683 5 ((683-1)/2) [true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 683) ^ ((683-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 683 5 ((683-1)/11) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 683) ^ ((683-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 683 5 ((683-1)/31) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p11,h11,p31,h31,True.intro⟩

theorem p691 : Nat.Prime 691 := by
  apply A154258.KernelPratt.prime_of_checked 691 3 [2,3,5,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 691 3 (691-1) [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 691) ^ ((691-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 691 3 ((691-1)/2) [true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 691) ^ ((691-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 691 3 ((691-1)/3) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 691) ^ ((691-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 691 3 ((691-1)/5) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 691) ^ ((691-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 691 3 ((691-1)/23) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p23,h23,True.intro⟩

theorem p751 : Nat.Prime 751 := by
  apply A154258.KernelPratt.prime_of_checked 751 3 [2,3,5,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 751 3 (751-1) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 751) ^ ((751-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 751 3 ((751-1)/2) [true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 751) ^ ((751-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 751 3 ((751-1)/3) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 751) ^ ((751-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 751 3 ((751-1)/5) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p5,h5,p5,h5,True.intro⟩

theorem p797 : Nat.Prime 797 := by
  apply A154258.KernelPratt.prime_of_checked 797 2 [2,2,199] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 797 2 (797-1) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 797) ^ ((797-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 797 2 ((797-1)/2) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 797) ^ ((797-1)/199) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 797 2 ((797-1)/199) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p199,h199,True.intro⟩

theorem p809 : Nat.Prime 809 := by
  apply A154258.KernelPratt.prime_of_checked 809 3 [2,2,2,101] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 809 3 (809-1) [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 809) ^ ((809-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 809 3 ((809-1)/2) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 809) ^ ((809-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 809 3 ((809-1)/101) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p101,h101,True.intro⟩

theorem p811 : Nat.Prime 811 := by
  apply A154258.KernelPratt.prime_of_checked 811 3 [2,3,3,3,3,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 811 3 (811-1) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 811) ^ ((811-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 811 3 ((811-1)/2) [true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 811) ^ ((811-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 811 3 ((811-1)/3) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 811) ^ ((811-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 811 3 ((811-1)/5) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p3,h3,p3,h3,p5,h5,True.intro⟩

theorem p853 : Nat.Prime 853 := by
  apply A154258.KernelPratt.prime_of_checked 853 2 [2,2,3,71] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 853 2 (853-1) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 853) ^ ((853-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/2) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 853) ^ ((853-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/3) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 853) ^ ((853-1)/71) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/71) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p71,h71,True.intro⟩

theorem p937 : Nat.Prime 937 := by
  apply A154258.KernelPratt.prime_of_checked 937 5 [2,2,2,3,3,13] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 937 5 (937-1) [false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 937) ^ ((937-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 937 5 ((937-1)/2) [false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 937) ^ ((937-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 937 5 ((937-1)/3) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 937) ^ ((937-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 937 5 ((937-1)/13) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p3,h3,p13,h13,True.intro⟩

theorem p1009 : Nat.Prime 1009 := by
  apply A154258.KernelPratt.prime_of_checked 1009 11 [2,2,2,2,3,3,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1009 11 (1009-1) [false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1009) ^ ((1009-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1009 11 ((1009-1)/2) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1009) ^ ((1009-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1009 11 ((1009-1)/3) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 1009) ^ ((1009-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1009 11 ((1009-1)/7) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p3,h3,p7,h7,True.intro⟩

theorem p1013 : Nat.Prime 1013 := by
  apply A154258.KernelPratt.prime_of_checked 1013 3 [2,2,11,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1013 3 (1013-1) [false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1013) ^ ((1013-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1013 3 ((1013-1)/2) [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1013) ^ ((1013-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1013 3 ((1013-1)/11) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 1013) ^ ((1013-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1013 3 ((1013-1)/23) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p23,h23,True.intro⟩

theorem p1019 : Nat.Prime 1019 := by
  apply A154258.KernelPratt.prime_of_checked 1019 2 [2,509] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1019 2 (1019-1) [false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1019) ^ ((1019-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1019 2 ((1019-1)/2) [true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h509 : (2 : ZMod 1019) ^ ((1019-1)/509) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1019 2 ((1019-1)/509) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p509,h509,True.intro⟩

theorem p1021 : Nat.Prime 1021 := by
  apply A154258.KernelPratt.prime_of_checked 1021 10 [2,2,3,5,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1021 10 (1021-1) [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1021) ^ ((1021-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1021 10 ((1021-1)/2) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1021) ^ ((1021-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1021 10 ((1021-1)/3) [false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 1021) ^ ((1021-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1021 10 ((1021-1)/5) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 1021) ^ ((1021-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1021 10 ((1021-1)/17) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p17,h17,True.intro⟩

end A154258.SharpPrimes
