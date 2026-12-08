import Mathlib
import SharpPrime14

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p460698231449207 : Nat.Prime 460698231449207 := by
  apply A154258.KernelPratt.prime_of_checked 460698231449207 5 [2,59,937,10289,404969] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 460698231449207 5 (460698231449207-1) [false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 460698231449207) ^ ((460698231449207-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 460698231449207 5 ((460698231449207-1)/2) [true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (5 : ZMod 460698231449207) ^ ((460698231449207-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 460698231449207 5 ((460698231449207-1)/59) [false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h937 : (5 : ZMod 460698231449207) ^ ((460698231449207-1)/937) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 460698231449207 5 ((460698231449207-1)/937) [false,true,true,false,false,false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10289 : (5 : ZMod 460698231449207) ^ ((460698231449207-1)/10289) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 460698231449207 5 ((460698231449207-1)/10289) [false,true,true,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h404969 : (5 : ZMod 460698231449207) ^ ((460698231449207-1)/404969) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 460698231449207 5 ((460698231449207-1)/404969) [false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p59,h59,p937,h937,p10289,h10289,p404969,h404969,True.intro⟩

theorem p601112027315519 : Nat.Prime 601112027315519 := by
  apply A154258.KernelPratt.prime_of_checked 601112027315519 11 [2,52524767,5722177] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 601112027315519 11 (601112027315519-1) [false,true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 601112027315519) ^ ((601112027315519-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 601112027315519 11 ((601112027315519-1)/2) [true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h52524767 : (11 : ZMod 601112027315519) ^ ((601112027315519-1)/52524767) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 601112027315519 11 ((601112027315519-1)/52524767) [false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5722177 : (11 : ZMod 601112027315519) ^ ((601112027315519-1)/5722177) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 601112027315519 11 ((601112027315519-1)/5722177) [false,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p52524767,h52524767,p5722177,h5722177,True.intro⟩

theorem p1294517950326947 : Nat.Prime 1294517950326947 := by
  apply A154258.KernelPratt.prime_of_checked 1294517950326947 2 [2,29,37,603223648801] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1294517950326947 2 (1294517950326947-1) [false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1294517950326947) ^ ((1294517950326947-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1294517950326947 2 ((1294517950326947-1)/2) [true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1294517950326947) ^ ((1294517950326947-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1294517950326947 2 ((1294517950326947-1)/29) [false,true,false,true,false,false,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 1294517950326947) ^ ((1294517950326947-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1294517950326947 2 ((1294517950326947-1)/37) [false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h603223648801 : (2 : ZMod 1294517950326947) ^ ((1294517950326947-1)/603223648801) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1294517950326947 2 ((1294517950326947-1)/603223648801) [false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p29,h29,p37,h37,p603223648801,h603223648801,True.intro⟩

theorem p1909197364559041 : Nat.Prime 1909197364559041 := by
  apply A154258.KernelPratt.prime_of_checked 1909197364559041 11 [2,2,2,2,2,2,3,3,5,67,20353,486133] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1909197364559041 11 (1909197364559041-1) [false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/2) [false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/3) [false,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/5) [false,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/67) [false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h20353 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/20353) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/20353) [false,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h486133 : (11 : ZMod 1909197364559041) ^ ((1909197364559041-1)/486133) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1909197364559041 11 ((1909197364559041-1)/486133) [false,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p3,h3,p5,h5,p67,h67,p20353,h20353,p486133,h486133,True.intro⟩

theorem p5894049284276863 : Nat.Prime 5894049284276863 := by
  apply A154258.KernelPratt.prime_of_checked 5894049284276863 3 [2,3,19,43,8513,10463,13499] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5894049284276863 3 (5894049284276863-1) [false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/2) [true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/3) [false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/19) [false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/43) [false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8513 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/8513) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/8513) [false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10463 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/10463) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/10463) [false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13499 : (3 : ZMod 5894049284276863) ^ ((5894049284276863-1)/13499) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5894049284276863 3 ((5894049284276863-1)/13499) [false,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p19,h19,p43,h43,p8513,h8513,p10463,h10463,p13499,h13499,True.intro⟩

theorem p7767107701961683 : Nat.Prime 7767107701961683 := by
  apply A154258.KernelPratt.prime_of_checked 7767107701961683 2 [2,3,1294517950326947] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7767107701961683 2 (7767107701961683-1) [false,true,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7767107701961683) ^ ((7767107701961683-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7767107701961683 2 ((7767107701961683-1)/2) [true,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7767107701961683) ^ ((7767107701961683-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7767107701961683 2 ((7767107701961683-1)/3) [false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1294517950326947 : (2 : ZMod 7767107701961683) ^ ((7767107701961683-1)/1294517950326947) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7767107701961683 2 ((7767107701961683-1)/1294517950326947) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p1294517950326947,h1294517950326947,True.intro⟩

theorem p9470635723474369 : Nat.Prime 9470635723474369 := by
  apply A154258.KernelPratt.prime_of_checked 9470635723474369 14 [2,2,2,2,2,2,3,17,409,7094236693] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 9470635723474369 14 (9470635723474369-1) [false,false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 9470635723474369) ^ ((9470635723474369-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9470635723474369 14 ((9470635723474369-1)/2) [false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 9470635723474369) ^ ((9470635723474369-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9470635723474369 14 ((9470635723474369-1)/3) [false,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (14 : ZMod 9470635723474369) ^ ((9470635723474369-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9470635723474369 14 ((9470635723474369-1)/17) [false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (14 : ZMod 9470635723474369) ^ ((9470635723474369-1)/409) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9470635723474369 14 ((9470635723474369-1)/409) [false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7094236693 : (14 : ZMod 9470635723474369) ^ ((9470635723474369-1)/7094236693) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 9470635723474369 14 ((9470635723474369-1)/7094236693) [false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p17,h17,p409,h409,p7094236693,h7094236693,True.intro⟩

theorem p18944531186578241 : Nat.Prime 18944531186578241 := by
  apply A154258.KernelPratt.prime_of_checked 18944531186578241 6 [2,2,2,2,2,2,5,307,192839283251] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 18944531186578241 6 (18944531186578241-1) [false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 18944531186578241) ^ ((18944531186578241-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18944531186578241 6 ((18944531186578241-1)/2) [false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 18944531186578241) ^ ((18944531186578241-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18944531186578241 6 ((18944531186578241-1)/5) [false,false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h307 : (6 : ZMod 18944531186578241) ^ ((18944531186578241-1)/307) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18944531186578241 6 ((18944531186578241-1)/307) [false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h192839283251 : (6 : ZMod 18944531186578241) ^ ((18944531186578241-1)/192839283251) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 18944531186578241 6 ((18944531186578241-1)/192839283251) [false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,p307,h307,p192839283251,h192839283251,True.intro⟩

theorem p25204897943532971 : Nat.Prime 25204897943532971 := by
  apply A154258.KernelPratt.prime_of_checked 25204897943532971 6 [2,5,13,193883830334869] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 25204897943532971 6 (25204897943532971-1) [false,true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 25204897943532971) ^ ((25204897943532971-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 25204897943532971 6 ((25204897943532971-1)/2) [true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 25204897943532971) ^ ((25204897943532971-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 25204897943532971 6 ((25204897943532971-1)/5) [false,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 25204897943532971) ^ ((25204897943532971-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 25204897943532971 6 ((25204897943532971-1)/13) [false,true,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193883830334869 : (6 : ZMod 25204897943532971) ^ ((25204897943532971-1)/193883830334869) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 25204897943532971 6 ((25204897943532971-1)/193883830334869) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p13,h13,p193883830334869,h193883830334869,True.intro⟩

theorem p118479695823750449 : Nat.Prime 118479695823750449 := by
  apply A154258.KernelPratt.prime_of_checked 118479695823750449 3 [2,2,2,2,11,10697831,62926783] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 118479695823750449 3 (118479695823750449-1) [false,false,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 118479695823750449) ^ ((118479695823750449-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118479695823750449 3 ((118479695823750449-1)/2) [false,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 118479695823750449) ^ ((118479695823750449-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118479695823750449 3 ((118479695823750449-1)/11) [false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10697831 : (3 : ZMod 118479695823750449) ^ ((118479695823750449-1)/10697831) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118479695823750449 3 ((118479695823750449-1)/10697831) [false,false,false,false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h62926783 : (3 : ZMod 118479695823750449) ^ ((118479695823750449-1)/62926783) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118479695823750449 3 ((118479695823750449-1)/62926783) [false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p11,h11,p10697831,h10697831,p62926783,h62926783,True.intro⟩

theorem p123603545028960457 : Nat.Prime 123603545028960457 := by
  apply A154258.KernelPratt.prime_of_checked 123603545028960457 5 [2,2,2,3,47,167,394631,1662701] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 123603545028960457 5 (123603545028960457-1) [false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/2) [false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/3) [false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/47) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/47) [false,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/167) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/167) [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h394631 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/394631) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/394631) [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1662701 : (5 : ZMod 123603545028960457) ^ ((123603545028960457-1)/1662701) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 123603545028960457 5 ((123603545028960457-1)/1662701) [false,false,false,true,false,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p47,h47,p167,h167,p394631,h394631,p1662701,h1662701,True.intro⟩

theorem p322001614598128547 : Nat.Prime 322001614598128547 := by
  apply A154258.KernelPratt.prime_of_checked 322001614598128547 5 [2,17,9470635723474369] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 322001614598128547 5 (322001614598128547-1) [false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 322001614598128547) ^ ((322001614598128547-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 322001614598128547 5 ((322001614598128547-1)/2) [true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 322001614598128547) ^ ((322001614598128547-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 322001614598128547 5 ((322001614598128547-1)/17) [false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9470635723474369 : (5 : ZMod 322001614598128547) ^ ((322001614598128547-1)/9470635723474369) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 322001614598128547 5 ((322001614598128547-1)/9470635723474369) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p17,h17,p9470635723474369,h9470635723474369,True.intro⟩

theorem p6100080207560942653 : Nat.Prime 6100080207560942653 := by
  apply A154258.KernelPratt.prime_of_checked 6100080207560942653 2 [2,2,3,3,7,153277,387677,407369] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6100080207560942653 2 (6100080207560942653-1) [false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/2) [false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/3) [false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/7) [false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h153277 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/153277) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/153277) [false,false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h387677 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/387677) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/387677) [false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h407369 : (2 : ZMod 6100080207560942653) ^ ((6100080207560942653-1)/407369) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6100080207560942653 2 ((6100080207560942653-1)/407369) [false,false,true,true,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p3,h3,p7,h7,p153277,h153277,p387677,h387677,p407369,h407369,True.intro⟩

theorem p16637144697601924987 : Nat.Prime 16637144697601924987 := by
  apply A154258.KernelPratt.prime_of_checked 16637144697601924987 2 [2,3,3,7,17,7767107701961683] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 16637144697601924987 2 (16637144697601924987-1) [false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 16637144697601924987) ^ ((16637144697601924987-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 16637144697601924987 2 ((16637144697601924987-1)/2) [true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 16637144697601924987) ^ ((16637144697601924987-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 16637144697601924987 2 ((16637144697601924987-1)/3) [false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 16637144697601924987) ^ ((16637144697601924987-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 16637144697601924987 2 ((16637144697601924987-1)/7) [false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 16637144697601924987) ^ ((16637144697601924987-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 16637144697601924987 2 ((16637144697601924987-1)/17) [false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7767107701961683 : (2 : ZMod 16637144697601924987) ^ ((16637144697601924987-1)/7767107701961683) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 16637144697601924987 2 ((16637144697601924987-1)/7767107701961683) [false,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p7,h7,p17,h17,p7767107701961683,h7767107701961683,True.intro⟩

theorem p51415502986594823663 : Nat.Prime 51415502986594823663 := by
  apply A154258.KernelPratt.prime_of_checked 51415502986594823663 5 [2,17,19,19,37,197,809,710381263] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 51415502986594823663 5 (51415502986594823663-1) [false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/2) [true,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/17) [false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/19) [false,true,false,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/37) [false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/197) [false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h809 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/809) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/809) [false,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h710381263 : (5 : ZMod 51415502986594823663) ^ ((51415502986594823663-1)/710381263) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 51415502986594823663 5 ((51415502986594823663-1)/710381263) [false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p17,h17,p19,h19,p19,h19,p37,h37,p197,h197,p809,h809,p710381263,h710381263,True.intro⟩

end A154258.SharpPrimes
