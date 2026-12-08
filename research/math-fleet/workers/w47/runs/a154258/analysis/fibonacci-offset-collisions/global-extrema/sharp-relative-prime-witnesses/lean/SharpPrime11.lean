import Mathlib
import SharpPrime10

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p394631 : Nat.Prime 394631 := by
  apply A154258.KernelPratt.prime_of_checked 394631 17 [2,5,19,31,67] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 394631 17 (394631-1) [false,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 394631) ^ ((394631-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394631 17 ((394631-1)/2) [true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 394631) ^ ((394631-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394631 17 ((394631-1)/5) [false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 394631) ^ ((394631-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394631 17 ((394631-1)/19) [false,true,false,false,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 394631) ^ ((394631-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394631 17 ((394631-1)/31) [false,true,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (17 : ZMod 394631) ^ ((394631-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394631 17 ((394631-1)/67) [false,true,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p19,h19,p31,h31,p67,h67,True.intro⟩

theorem p404969 : Nat.Prime 404969 := by
  apply A154258.KernelPratt.prime_of_checked 404969 3 [2,2,2,223,227] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 404969 3 (404969-1) [false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 404969) ^ ((404969-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 404969 3 ((404969-1)/2) [false,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (3 : ZMod 404969) ^ ((404969-1)/223) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 404969 3 ((404969-1)/223) [false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (3 : ZMod 404969) ^ ((404969-1)/227) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 404969 3 ((404969-1)/227) [false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p223,h223,p227,h227,True.intro⟩

theorem p407369 : Nat.Prime 407369 := by
  apply A154258.KernelPratt.prime_of_checked 407369 3 [2,2,2,13,3917] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 407369 3 (407369-1) [false,false,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 407369) ^ ((407369-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 407369 3 ((407369-1)/2) [false,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 407369) ^ ((407369-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 407369 3 ((407369-1)/13) [false,false,false,true,false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3917 : (3 : ZMod 407369) ^ ((407369-1)/3917) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 407369 3 ((407369-1)/3917) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p13,h13,p3917,h3917,True.intro⟩

theorem p411197 : Nat.Prime 411197 := by
  apply A154258.KernelPratt.prime_of_checked 411197 2 [2,2,17,6047] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 411197 2 (411197-1) [false,false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 411197) ^ ((411197-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 411197 2 ((411197-1)/2) [false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 411197) ^ ((411197-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 411197 2 ((411197-1)/17) [false,false,true,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6047 : (2 : ZMod 411197) ^ ((411197-1)/6047) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 411197 2 ((411197-1)/6047) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p17,h17,p6047,h6047,True.intro⟩

theorem p424121 : Nat.Prime 424121 := by
  apply A154258.KernelPratt.prime_of_checked 424121 3 [2,2,2,5,23,461] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 424121 3 (424121-1) [false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 424121) ^ ((424121-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 424121 3 ((424121-1)/2) [false,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 424121) ^ ((424121-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 424121 3 ((424121-1)/5) [false,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 424121) ^ ((424121-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 424121 3 ((424121-1)/23) [false,false,false,true,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h461 : (3 : ZMod 424121) ^ ((424121-1)/461) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 424121 3 ((424121-1)/461) [false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p5,h5,p23,h23,p461,h461,True.intro⟩

theorem p486133 : Nat.Prime 486133 := by
  apply A154258.KernelPratt.prime_of_checked 486133 2 [2,2,3,17,2383] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 486133 2 (486133-1) [false,false,true,false,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 486133) ^ ((486133-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 486133 2 ((486133-1)/2) [false,true,false,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 486133) ^ ((486133-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 486133 2 ((486133-1)/3) [false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 486133) ^ ((486133-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 486133 2 ((486133-1)/17) [false,false,true,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2383 : (2 : ZMod 486133) ^ ((486133-1)/2383) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 486133 2 ((486133-1)/2383) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p17,h17,p2383,h2383,True.intro⟩

theorem p535967 : Nat.Prime 535967 := by
  apply A154258.KernelPratt.prime_of_checked 535967 5 [2,73,3671] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 535967 5 (535967-1) [false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 535967) ^ ((535967-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 535967 5 ((535967-1)/2) [true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 535967) ^ ((535967-1)/73) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 535967 5 ((535967-1)/73) [false,true,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3671 : (5 : ZMod 535967) ^ ((535967-1)/3671) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 535967 5 ((535967-1)/3671) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p73,h73,p3671,h3671,True.intro⟩

theorem p673093 : Nat.Prime 673093 := by
  apply A154258.KernelPratt.prime_of_checked 673093 5 [2,2,3,3,7,2671] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 673093 5 (673093-1) [false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 673093) ^ ((673093-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 673093 5 ((673093-1)/2) [false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 673093) ^ ((673093-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 673093 5 ((673093-1)/3) [false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 673093) ^ ((673093-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 673093 5 ((673093-1)/7) [false,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2671 : (5 : ZMod 673093) ^ ((673093-1)/2671) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 673093 5 ((673093-1)/2671) [false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p3,h3,p7,h7,p2671,h2671,True.intro⟩

theorem p689789 : Nat.Prime 689789 := by
  apply A154258.KernelPratt.prime_of_checked 689789 2 [2,2,11,61,257] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 689789 2 (689789-1) [false,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 689789) ^ ((689789-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 689789 2 ((689789-1)/2) [false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 689789) ^ ((689789-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 689789 2 ((689789-1)/11) [false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 689789) ^ ((689789-1)/61) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 689789 2 ((689789-1)/61) [false,false,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h257 : (2 : ZMod 689789) ^ ((689789-1)/257) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 689789 2 ((689789-1)/257) [false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p61,h61,p257,h257,True.intro⟩

theorem p707279 : Nat.Prime 707279 := by
  apply A154258.KernelPratt.prime_of_checked 707279 11 [2,11,13,2473] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 707279 11 (707279-1) [false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 707279) ^ ((707279-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 707279 11 ((707279-1)/2) [true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 707279) ^ ((707279-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 707279 11 ((707279-1)/11) [false,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 707279) ^ ((707279-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 707279 11 ((707279-1)/13) [false,true,true,false,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2473 : (11 : ZMod 707279) ^ ((707279-1)/2473) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 707279 11 ((707279-1)/2473) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p11,h11,p13,h13,p2473,h2473,True.intro⟩

theorem p710009 : Nat.Prime 710009 := by
  apply A154258.KernelPratt.prime_of_checked 710009 3 [2,2,2,13,6827] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 710009 3 (710009-1) [false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 710009) ^ ((710009-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710009 3 ((710009-1)/2) [false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 710009) ^ ((710009-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710009 3 ((710009-1)/13) [false,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6827 : (3 : ZMod 710009) ^ ((710009-1)/6827) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710009 3 ((710009-1)/6827) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p13,h13,p6827,h6827,True.intro⟩

theorem p717919 : Nat.Prime 717919 := by
  apply A154258.KernelPratt.prime_of_checked 717919 3 [2,3,119653] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 717919 3 (717919-1) [false,true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 717919) ^ ((717919-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 717919 3 ((717919-1)/2) [true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 717919) ^ ((717919-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 717919 3 ((717919-1)/3) [false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h119653 : (3 : ZMod 717919) ^ ((717919-1)/119653) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 717919 3 ((717919-1)/119653) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p119653,h119653,True.intro⟩

theorem p836071 : Nat.Prime 836071 := by
  apply A154258.KernelPratt.prime_of_checked 836071 3 [2,3,5,29,31,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 836071 3 (836071-1) [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 836071) ^ ((836071-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 836071 3 ((836071-1)/2) [true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 836071) ^ ((836071-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 836071 3 ((836071-1)/3) [false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 836071) ^ ((836071-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 836071 3 ((836071-1)/5) [false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 836071) ^ ((836071-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 836071 3 ((836071-1)/29) [false,true,true,true,true,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 836071) ^ ((836071-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 836071 3 ((836071-1)/31) [false,true,false,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p29,h29,p31,h31,p31,h31,True.intro⟩

theorem p1047737 : Nat.Prime 1047737 := by
  apply A154258.KernelPratt.prime_of_checked 1047737 5 [2,2,2,19,61,113] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1047737 5 (1047737-1) [false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1047737) ^ ((1047737-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1047737 5 ((1047737-1)/2) [false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 1047737) ^ ((1047737-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1047737 5 ((1047737-1)/19) [false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 1047737) ^ ((1047737-1)/61) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1047737 5 ((1047737-1)/61) [false,false,false,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 1047737) ^ ((1047737-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1047737 5 ((1047737-1)/113) [false,false,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p19,h19,p61,h61,p113,h113,True.intro⟩

theorem p1598197 : Nat.Prime 1598197 := by
  apply A154258.KernelPratt.prime_of_checked 1598197 2 [2,2,3,133183] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1598197 2 (1598197-1) [false,false,true,false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1598197) ^ ((1598197-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1598197 2 ((1598197-1)/2) [false,true,false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1598197) ^ ((1598197-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1598197 2 ((1598197-1)/3) [false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h133183 : (2 : ZMod 1598197) ^ ((1598197-1)/133183) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1598197 2 ((1598197-1)/133183) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p133183,h133183,True.intro⟩

end A154258.SharpPrimes
