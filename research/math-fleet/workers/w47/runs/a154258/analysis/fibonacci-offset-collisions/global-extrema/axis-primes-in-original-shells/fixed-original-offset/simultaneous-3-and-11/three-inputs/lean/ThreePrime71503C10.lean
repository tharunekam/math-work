import Mathlib
import ThreePrime71503C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime5111658499 : Nat.Prime 5111658499 := by
  apply prime_of_checked 5111658499 2 [2,3,17,50114299] (by decide +kernel)
  · exact @power_one 5111658499 2 (5111658499-1) [false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111658499)^((5111658499-1)/2) ≠ 1 :=
      @power_ne_one 5111658499 2 ((5111658499-1)/2) [true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5111658499)^((5111658499-1)/3) ≠ 1 :=
      @power_ne_one 5111658499 2 ((5111658499-1)/3) [false,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 5111658499)^((5111658499-1)/17) ≠ 1 :=
      @power_ne_one 5111658499 2 ((5111658499-1)/17) [false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h50114299 : (2 : ZMod 5111658499)^((5111658499-1)/50114299) ≠ 1 :=
      @power_ne_one 5111658499 2 ((5111658499-1)/50114299) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime50114299,h50114299,True.intro⟩

theorem prime5111693897 : Nat.Prime 5111693897 := by
  apply prime_of_checked 5111693897 3 [2,2,2,199,3210863] (by decide +kernel)
  · exact @power_one 5111693897 3 (5111693897-1) [false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5111693897)^((5111693897-1)/2) ≠ 1 :=
      @power_ne_one 5111693897 3 ((5111693897-1)/2) [false,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 5111693897)^((5111693897-1)/199) ≠ 1 :=
      @power_ne_one 5111693897 3 ((5111693897-1)/199) [false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3210863 : (3 : ZMod 5111693897)^((5111693897-1)/3210863) ≠ 1 :=
      @power_ne_one 5111693897 3 ((5111693897-1)/3210863) [false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime199,h199,prime3210863,h3210863,True.intro⟩

theorem prime5111704723 : Nat.Prime 5111704723 := by
  apply prime_of_checked 5111704723 2 [2,3,43,43,523,881] (by decide +kernel)
  · exact @power_one 5111704723 2 (5111704723-1) [false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111704723)^((5111704723-1)/2) ≠ 1 :=
      @power_ne_one 5111704723 2 ((5111704723-1)/2) [true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5111704723)^((5111704723-1)/3) ≠ 1 :=
      @power_ne_one 5111704723 2 ((5111704723-1)/3) [false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 5111704723)^((5111704723-1)/43) ≠ 1 :=
      @power_ne_one 5111704723 2 ((5111704723-1)/43) [false,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h523 : (2 : ZMod 5111704723)^((5111704723-1)/523) ≠ 1 :=
      @power_ne_one 5111704723 2 ((5111704723-1)/523) [false,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h881 : (2 : ZMod 5111704723)^((5111704723-1)/881) ≠ 1 :=
      @power_ne_one 5111704723 2 ((5111704723-1)/881) [false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime43,h43,prime43,h43,prime523,h523,prime881,h881,True.intro⟩

theorem prime5111704867 : Nat.Prime 5111704867 := by
  apply prime_of_checked 5111704867 2 [2,3,47,18126613] (by decide +kernel)
  · exact @power_one 5111704867 2 (5111704867-1) [false,true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111704867)^((5111704867-1)/2) ≠ 1 :=
      @power_ne_one 5111704867 2 ((5111704867-1)/2) [true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5111704867)^((5111704867-1)/3) ≠ 1 :=
      @power_ne_one 5111704867 2 ((5111704867-1)/3) [false,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 5111704867)^((5111704867-1)/47) ≠ 1 :=
      @power_ne_one 5111704867 2 ((5111704867-1)/47) [false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18126613 : (2 : ZMod 5111704867)^((5111704867-1)/18126613) ≠ 1 :=
      @power_ne_one 5111704867 2 ((5111704867-1)/18126613) [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime47,h47,prime18126613,h18126613,True.intro⟩

theorem prime5111989109 : Nat.Prime 5111989109 := by
  apply prime_of_checked 5111989109 2 [2,2,23,55565099] (by decide +kernel)
  · exact @power_one 5111989109 2 (5111989109-1) [false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5111989109)^((5111989109-1)/2) ≠ 1 :=
      @power_ne_one 5111989109 2 ((5111989109-1)/2) [false,true,false,true,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 5111989109)^((5111989109-1)/23) ≠ 1 :=
      @power_ne_one 5111989109 2 ((5111989109-1)/23) [false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h55565099 : (2 : ZMod 5111989109)^((5111989109-1)/55565099) ≠ 1 :=
      @power_ne_one 5111989109 2 ((5111989109-1)/55565099) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23,h23,prime55565099,h55565099,True.intro⟩

theorem prime5112144071 : Nat.Prime 5112144071 := by
  apply prime_of_checked 5112144071 11 [2,5,11,29,1602553] (by decide +kernel)
  · exact @power_one 5112144071 11 (5112144071-1) [false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5112144071)^((5112144071-1)/2) ≠ 1 :=
      @power_ne_one 5112144071 11 ((5112144071-1)/2) [true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 5112144071)^((5112144071-1)/5) ≠ 1 :=
      @power_ne_one 5112144071 11 ((5112144071-1)/5) [false,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 5112144071)^((5112144071-1)/11) ≠ 1 :=
      @power_ne_one 5112144071 11 ((5112144071-1)/11) [false,true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 5112144071)^((5112144071-1)/29) ≠ 1 :=
      @power_ne_one 5112144071 11 ((5112144071-1)/29) [false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1602553 : (11 : ZMod 5112144071)^((5112144071-1)/1602553) ≠ 1 :=
      @power_ne_one 5112144071 11 ((5112144071-1)/1602553) [false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime29,h29,prime1602553,h1602553,True.intro⟩

theorem prime5112278279 : Nat.Prime 5112278279 := by
  apply prime_of_checked 5112278279 11 [2,2556139139] (by decide +kernel)
  · exact @power_one 5112278279 11 (5112278279-1) [false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5112278279)^((5112278279-1)/2) ≠ 1 :=
      @power_ne_one 5112278279 11 ((5112278279-1)/2) [true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2556139139 : (11 : ZMod 5112278279)^((5112278279-1)/2556139139) ≠ 1 :=
      @power_ne_one 5112278279 11 ((5112278279-1)/2556139139) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2556139139,h2556139139,True.intro⟩

theorem prime5112302731 : Nat.Prime 5112302731 := by
  apply prime_of_checked 5112302731 7 [2,3,5,17,10024123] (by decide +kernel)
  · exact @power_one 5112302731 7 (5112302731-1) [false,true,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5112302731)^((5112302731-1)/2) ≠ 1 :=
      @power_ne_one 5112302731 7 ((5112302731-1)/2) [true,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5112302731)^((5112302731-1)/3) ≠ 1 :=
      @power_ne_one 5112302731 7 ((5112302731-1)/3) [false,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5112302731)^((5112302731-1)/5) ≠ 1 :=
      @power_ne_one 5112302731 7 ((5112302731-1)/5) [false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 5112302731)^((5112302731-1)/17) ≠ 1 :=
      @power_ne_one 5112302731 7 ((5112302731-1)/17) [false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10024123 : (7 : ZMod 5112302731)^((5112302731-1)/10024123) ≠ 1 :=
      @power_ne_one 5112302731 7 ((5112302731-1)/10024123) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime17,h17,prime10024123,h10024123,True.intro⟩

theorem prime5112306559 : Nat.Prime 5112306559 := by
  apply prime_of_checked 5112306559 3 [2,3,3,1621,175211] (by decide +kernel)
  · exact @power_one 5112306559 3 (5112306559-1) [false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5112306559)^((5112306559-1)/2) ≠ 1 :=
      @power_ne_one 5112306559 3 ((5112306559-1)/2) [true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5112306559)^((5112306559-1)/3) ≠ 1 :=
      @power_ne_one 5112306559 3 ((5112306559-1)/3) [false,true,false,true,false,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1621 : (3 : ZMod 5112306559)^((5112306559-1)/1621) ≠ 1 :=
      @power_ne_one 5112306559 3 ((5112306559-1)/1621) [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h175211 : (3 : ZMod 5112306559)^((5112306559-1)/175211) ≠ 1 :=
      @power_ne_one 5112306559 3 ((5112306559-1)/175211) [false,true,false,true,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime1621,h1621,prime175211,h175211,True.intro⟩

theorem prime5112306923 : Nat.Prime 5112306923 := by
  apply prime_of_checked 5112306923 2 [2,23,1151,96557] (by decide +kernel)
  · exact @power_one 5112306923 2 (5112306923-1) [false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112306923)^((5112306923-1)/2) ≠ 1 :=
      @power_ne_one 5112306923 2 ((5112306923-1)/2) [true,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 5112306923)^((5112306923-1)/23) ≠ 1 :=
      @power_ne_one 5112306923 2 ((5112306923-1)/23) [false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1151 : (2 : ZMod 5112306923)^((5112306923-1)/1151) ≠ 1 :=
      @power_ne_one 5112306923 2 ((5112306923-1)/1151) [false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h96557 : (2 : ZMod 5112306923)^((5112306923-1)/96557) ≠ 1 :=
      @power_ne_one 5112306923 2 ((5112306923-1)/96557) [false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime1151,h1151,prime96557,h96557,True.intro⟩

theorem prime5112340489 : Nat.Prime 5112340489 := by
  apply prime_of_checked 5112340489 23 [2,2,2,3,3,3,19,19,65563] (by decide +kernel)
  · exact @power_one 5112340489 23 (5112340489-1) [false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 5112340489)^((5112340489-1)/2) ≠ 1 :=
      @power_ne_one 5112340489 23 ((5112340489-1)/2) [false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (23 : ZMod 5112340489)^((5112340489-1)/3) ≠ 1 :=
      @power_ne_one 5112340489 23 ((5112340489-1)/3) [false,false,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (23 : ZMod 5112340489)^((5112340489-1)/19) ≠ 1 :=
      @power_ne_one 5112340489 23 ((5112340489-1)/19) [false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h65563 : (23 : ZMod 5112340489)^((5112340489-1)/65563) ≠ 1 :=
      @power_ne_one 5112340489 23 ((5112340489-1)/65563) [false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime19,h19,prime19,h19,prime65563,h65563,True.intro⟩

theorem prime5112428329 : Nat.Prime 5112428329 := by
  apply prime_of_checked 5112428329 11 [2,2,2,3,3,7,7,29,107,467] (by decide +kernel)
  · exact @power_one 5112428329 11 (5112428329-1) [false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5112428329)^((5112428329-1)/2) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/2) [false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 5112428329)^((5112428329-1)/3) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/3) [false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 5112428329)^((5112428329-1)/7) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/7) [false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 5112428329)^((5112428329-1)/29) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/29) [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 5112428329)^((5112428329-1)/107) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/107) [false,false,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h467 : (11 : ZMod 5112428329)^((5112428329-1)/467) ≠ 1 :=
      @power_ne_one 5112428329 11 ((5112428329-1)/467) [false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime29,h29,prime107,h107,prime467,h467,True.intro⟩

theorem prime5112482153 : Nat.Prime 5112482153 := by
  apply prime_of_checked 5112482153 3 [2,2,2,19,29,47,24677] (by decide +kernel)
  · exact @power_one 5112482153 3 (5112482153-1) [false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5112482153)^((5112482153-1)/2) ≠ 1 :=
      @power_ne_one 5112482153 3 ((5112482153-1)/2) [false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 5112482153)^((5112482153-1)/19) ≠ 1 :=
      @power_ne_one 5112482153 3 ((5112482153-1)/19) [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 5112482153)^((5112482153-1)/29) ≠ 1 :=
      @power_ne_one 5112482153 3 ((5112482153-1)/29) [false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 5112482153)^((5112482153-1)/47) ≠ 1 :=
      @power_ne_one 5112482153 3 ((5112482153-1)/47) [false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h24677 : (3 : ZMod 5112482153)^((5112482153-1)/24677) ≠ 1 :=
      @power_ne_one 5112482153 3 ((5112482153-1)/24677) [false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime19,h19,prime29,h29,prime47,h47,prime24677,h24677,True.intro⟩

theorem prime5112482569 : Nat.Prime 5112482569 := by
  apply prime_of_checked 5112482569 14 [2,2,2,3,4201,50707] (by decide +kernel)
  · exact @power_one 5112482569 14 (5112482569-1) [false,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 5112482569)^((5112482569-1)/2) ≠ 1 :=
      @power_ne_one 5112482569 14 ((5112482569-1)/2) [false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 5112482569)^((5112482569-1)/3) ≠ 1 :=
      @power_ne_one 5112482569 14 ((5112482569-1)/3) [false,false,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4201 : (14 : ZMod 5112482569)^((5112482569-1)/4201) ≠ 1 :=
      @power_ne_one 5112482569 14 ((5112482569-1)/4201) [false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h50707 : (14 : ZMod 5112482569)^((5112482569-1)/50707) ≠ 1 :=
      @power_ne_one 5112482569 14 ((5112482569-1)/50707) [false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime4201,h4201,prime50707,h50707,True.intro⟩

theorem prime5112525937 : Nat.Prime 5112525937 := by
  apply prime_of_checked 5112525937 5 [2,2,2,2,3,7,7,43,50551] (by decide +kernel)
  · exact @power_one 5112525937 5 (5112525937-1) [false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5112525937)^((5112525937-1)/2) ≠ 1 :=
      @power_ne_one 5112525937 5 ((5112525937-1)/2) [false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5112525937)^((5112525937-1)/3) ≠ 1 :=
      @power_ne_one 5112525937 5 ((5112525937-1)/3) [false,false,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 5112525937)^((5112525937-1)/7) ≠ 1 :=
      @power_ne_one 5112525937 5 ((5112525937-1)/7) [false,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 5112525937)^((5112525937-1)/43) ≠ 1 :=
      @power_ne_one 5112525937 5 ((5112525937-1)/43) [false,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h50551 : (5 : ZMod 5112525937)^((5112525937-1)/50551) ≠ 1 :=
      @power_ne_one 5112525937 5 ((5112525937-1)/50551) [false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime43,h43,prime50551,h50551,True.intro⟩

theorem prime5112536747 : Nat.Prime 5112536747 := by
  apply prime_of_checked 5112536747 2 [2,16889,151357] (by decide +kernel)
  · exact @power_one 5112536747 2 (5112536747-1) [false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112536747)^((5112536747-1)/2) ≠ 1 :=
      @power_ne_one 5112536747 2 ((5112536747-1)/2) [true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16889 : (2 : ZMod 5112536747)^((5112536747-1)/16889) ≠ 1 :=
      @power_ne_one 5112536747 2 ((5112536747-1)/16889) [false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151357 : (2 : ZMod 5112536747)^((5112536747-1)/151357) ≠ 1 :=
      @power_ne_one 5112536747 2 ((5112536747-1)/151357) [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime16889,h16889,prime151357,h151357,True.intro⟩

theorem prime5112536873 : Nat.Prime 5112536873 := by
  apply prime_of_checked 5112536873 5 [2,2,2,19,19,109,109,149] (by decide +kernel)
  · exact @power_one 5112536873 5 (5112536873-1) [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5112536873)^((5112536873-1)/2) ≠ 1 :=
      @power_ne_one 5112536873 5 ((5112536873-1)/2) [false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 5112536873)^((5112536873-1)/19) ≠ 1 :=
      @power_ne_one 5112536873 5 ((5112536873-1)/19) [false,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 5112536873)^((5112536873-1)/109) ≠ 1 :=
      @power_ne_one 5112536873 5 ((5112536873-1)/109) [false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (5 : ZMod 5112536873)^((5112536873-1)/149) ≠ 1 :=
      @power_ne_one 5112536873 5 ((5112536873-1)/149) [false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime19,h19,prime19,h19,prime109,h109,prime109,h109,prime149,h149,True.intro⟩

theorem prime5112557579 : Nat.Prime 5112557579 := by
  apply prime_of_checked 5112557579 2 [2,337,7585397] (by decide +kernel)
  · exact @power_one 5112557579 2 (5112557579-1) [false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112557579)^((5112557579-1)/2) ≠ 1 :=
      @power_ne_one 5112557579 2 ((5112557579-1)/2) [true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 5112557579)^((5112557579-1)/337) ≠ 1 :=
      @power_ne_one 5112557579 2 ((5112557579-1)/337) [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7585397 : (2 : ZMod 5112557579)^((5112557579-1)/7585397) ≠ 1 :=
      @power_ne_one 5112557579 2 ((5112557579-1)/7585397) [false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime337,h337,prime7585397,h7585397,True.intro⟩

theorem prime5112622139 : Nat.Prime 5112622139 := by
  apply prime_of_checked 5112622139 2 [2,13,13,15126101] (by decide +kernel)
  · exact @power_one 5112622139 2 (5112622139-1) [false,true,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112622139)^((5112622139-1)/2) ≠ 1 :=
      @power_ne_one 5112622139 2 ((5112622139-1)/2) [true,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 5112622139)^((5112622139-1)/13) ≠ 1 :=
      @power_ne_one 5112622139 2 ((5112622139-1)/13) [false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15126101 : (2 : ZMod 5112622139)^((5112622139-1)/15126101) ≠ 1 :=
      @power_ne_one 5112622139 2 ((5112622139-1)/15126101) [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime13,h13,prime15126101,h15126101,True.intro⟩

theorem prime5112624137 : Nat.Prime 5112624137 := by
  apply prime_of_checked 5112624137 3 [2,2,2,29,22037173] (by decide +kernel)
  · exact @power_one 5112624137 3 (5112624137-1) [false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5112624137)^((5112624137-1)/2) ≠ 1 :=
      @power_ne_one 5112624137 3 ((5112624137-1)/2) [false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 5112624137)^((5112624137-1)/29) ≠ 1 :=
      @power_ne_one 5112624137 3 ((5112624137-1)/29) [false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22037173 : (3 : ZMod 5112624137)^((5112624137-1)/22037173) ≠ 1 :=
      @power_ne_one 5112624137 3 ((5112624137-1)/22037173) [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime22037173,h22037173,True.intro⟩

theorem prime5112624697 : Nat.Prime 5112624697 := by
  apply prime_of_checked 5112624697 5 [2,2,2,3,1571,135599] (by decide +kernel)
  · exact @power_one 5112624697 5 (5112624697-1) [false,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5112624697)^((5112624697-1)/2) ≠ 1 :=
      @power_ne_one 5112624697 5 ((5112624697-1)/2) [false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5112624697)^((5112624697-1)/3) ≠ 1 :=
      @power_ne_one 5112624697 5 ((5112624697-1)/3) [false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1571 : (5 : ZMod 5112624697)^((5112624697-1)/1571) ≠ 1 :=
      @power_ne_one 5112624697 5 ((5112624697-1)/1571) [false,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h135599 : (5 : ZMod 5112624697)^((5112624697-1)/135599) ≠ 1 :=
      @power_ne_one 5112624697 5 ((5112624697-1)/135599) [false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1571,h1571,prime135599,h135599,True.intro⟩

theorem prime5112624731 : Nat.Prime 5112624731 := by
  apply prime_of_checked 5112624731 2 [2,5,439,1164607] (by decide +kernel)
  · exact @power_one 5112624731 2 (5112624731-1) [false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112624731)^((5112624731-1)/2) ≠ 1 :=
      @power_ne_one 5112624731 2 ((5112624731-1)/2) [true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5112624731)^((5112624731-1)/5) ≠ 1 :=
      @power_ne_one 5112624731 2 ((5112624731-1)/5) [false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (2 : ZMod 5112624731)^((5112624731-1)/439) ≠ 1 :=
      @power_ne_one 5112624731 2 ((5112624731-1)/439) [false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1164607 : (2 : ZMod 5112624731)^((5112624731-1)/1164607) ≠ 1 :=
      @power_ne_one 5112624731 2 ((5112624731-1)/1164607) [false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime439,h439,prime1164607,h1164607,True.intro⟩

theorem prime5112632659 : Nat.Prime 5112632659 := by
  apply prime_of_checked 5112632659 7 [2,3,7,7,17389907] (by decide +kernel)
  · exact @power_one 5112632659 7 (5112632659-1) [false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5112632659)^((5112632659-1)/2) ≠ 1 :=
      @power_ne_one 5112632659 7 ((5112632659-1)/2) [true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5112632659)^((5112632659-1)/3) ≠ 1 :=
      @power_ne_one 5112632659 7 ((5112632659-1)/3) [false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 5112632659)^((5112632659-1)/7) ≠ 1 :=
      @power_ne_one 5112632659 7 ((5112632659-1)/7) [false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17389907 : (7 : ZMod 5112632659)^((5112632659-1)/17389907) ≠ 1 :=
      @power_ne_one 5112632659 7 ((5112632659-1)/17389907) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime17389907,h17389907,True.intro⟩

theorem prime5112657899 : Nat.Prime 5112657899 := by
  apply prime_of_checked 5112657899 2 [2,827,3091087] (by decide +kernel)
  · exact @power_one 5112657899 2 (5112657899-1) [false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112657899)^((5112657899-1)/2) ≠ 1 :=
      @power_ne_one 5112657899 2 ((5112657899-1)/2) [true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h827 : (2 : ZMod 5112657899)^((5112657899-1)/827) ≠ 1 :=
      @power_ne_one 5112657899 2 ((5112657899-1)/827) [false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3091087 : (2 : ZMod 5112657899)^((5112657899-1)/3091087) ≠ 1 :=
      @power_ne_one 5112657899 2 ((5112657899-1)/3091087) [false,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime827,h827,prime3091087,h3091087,True.intro⟩

theorem prime5112660169 : Nat.Prime 5112660169 := by
  apply prime_of_checked 5112660169 17 [2,2,2,3,3,3,7,11,307399] (by decide +kernel)
  · exact @power_one 5112660169 17 (5112660169-1) [false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 5112660169)^((5112660169-1)/2) ≠ 1 :=
      @power_ne_one 5112660169 17 ((5112660169-1)/2) [false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 5112660169)^((5112660169-1)/3) ≠ 1 :=
      @power_ne_one 5112660169 17 ((5112660169-1)/3) [false,false,false,true,true,false,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 5112660169)^((5112660169-1)/7) ≠ 1 :=
      @power_ne_one 5112660169 17 ((5112660169-1)/7) [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 5112660169)^((5112660169-1)/11) ≠ 1 :=
      @power_ne_one 5112660169 17 ((5112660169-1)/11) [false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h307399 : (17 : ZMod 5112660169)^((5112660169-1)/307399) ≠ 1 :=
      @power_ne_one 5112660169 17 ((5112660169-1)/307399) [false,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime11,h11,prime307399,h307399,True.intro⟩

theorem prime5112661261 : Nat.Prime 5112661261 := by
  apply prime_of_checked 5112661261 10 [2,2,3,5,7,17,23,163,191] (by decide +kernel)
  · exact @power_one 5112661261 10 (5112661261-1) [false,false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5112661261)^((5112661261-1)/2) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/2) [false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5112661261)^((5112661261-1)/3) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/3) [false,false,true,false,false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 5112661261)^((5112661261-1)/5) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/5) [false,false,true,true,true,false,false,true,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 5112661261)^((5112661261-1)/7) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/7) [false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 5112661261)^((5112661261-1)/17) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/17) [false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 5112661261)^((5112661261-1)/23) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/23) [false,false,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (10 : ZMod 5112661261)^((5112661261-1)/163) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/163) [false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (10 : ZMod 5112661261)^((5112661261-1)/191) ≠ 1 :=
      @power_ne_one 5112661261 10 ((5112661261-1)/191) [false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime17,h17,prime23,h23,prime163,h163,prime191,h191,True.intro⟩

theorem prime5112667633 : Nat.Prime 5112667633 := by
  apply prime_of_checked 5112667633 5 [2,2,2,2,3,397,268297] (by decide +kernel)
  · exact @power_one 5112667633 5 (5112667633-1) [false,false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5112667633)^((5112667633-1)/2) ≠ 1 :=
      @power_ne_one 5112667633 5 ((5112667633-1)/2) [false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5112667633)^((5112667633-1)/3) ≠ 1 :=
      @power_ne_one 5112667633 5 ((5112667633-1)/3) [false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (5 : ZMod 5112667633)^((5112667633-1)/397) ≠ 1 :=
      @power_ne_one 5112667633 5 ((5112667633-1)/397) [false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h268297 : (5 : ZMod 5112667633)^((5112667633-1)/268297) ≠ 1 :=
      @power_ne_one 5112667633 5 ((5112667633-1)/268297) [false,false,false,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime397,h397,prime268297,h268297,True.intro⟩

theorem prime5112673403 : Nat.Prime 5112673403 := by
  apply prime_of_checked 5112673403 2 [2,21143,120907] (by decide +kernel)
  · exact @power_one 5112673403 2 (5112673403-1) [false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112673403)^((5112673403-1)/2) ≠ 1 :=
      @power_ne_one 5112673403 2 ((5112673403-1)/2) [true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h21143 : (2 : ZMod 5112673403)^((5112673403-1)/21143) ≠ 1 :=
      @power_ne_one 5112673403 2 ((5112673403-1)/21143) [false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h120907 : (2 : ZMod 5112673403)^((5112673403-1)/120907) ≠ 1 :=
      @power_ne_one 5112673403 2 ((5112673403-1)/120907) [false,true,true,true,false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime21143,h21143,prime120907,h120907,True.intro⟩

theorem prime5112674851 : Nat.Prime 5112674851 := by
  apply prime_of_checked 5112674851 3 [2,3,5,5,19,1793921] (by decide +kernel)
  · exact @power_one 5112674851 3 (5112674851-1) [false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5112674851)^((5112674851-1)/2) ≠ 1 :=
      @power_ne_one 5112674851 3 ((5112674851-1)/2) [true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5112674851)^((5112674851-1)/3) ≠ 1 :=
      @power_ne_one 5112674851 3 ((5112674851-1)/3) [false,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 5112674851)^((5112674851-1)/5) ≠ 1 :=
      @power_ne_one 5112674851 3 ((5112674851-1)/5) [false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 5112674851)^((5112674851-1)/19) ≠ 1 :=
      @power_ne_one 5112674851 3 ((5112674851-1)/19) [false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1793921 : (3 : ZMod 5112674851)^((5112674851-1)/1793921) ≠ 1 :=
      @power_ne_one 5112674851 3 ((5112674851-1)/1793921) [false,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime19,h19,prime1793921,h1793921,True.intro⟩

theorem prime5112677503 : Nat.Prime 5112677503 := by
  apply prime_of_checked 5112677503 5 [2,3,3,3,523,181031] (by decide +kernel)
  · exact @power_one 5112677503 5 (5112677503-1) [false,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5112677503)^((5112677503-1)/2) ≠ 1 :=
      @power_ne_one 5112677503 5 ((5112677503-1)/2) [true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5112677503)^((5112677503-1)/3) ≠ 1 :=
      @power_ne_one 5112677503 5 ((5112677503-1)/3) [false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h523 : (5 : ZMod 5112677503)^((5112677503-1)/523) ≠ 1 :=
      @power_ne_one 5112677503 5 ((5112677503-1)/523) [false,true,false,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181031 : (5 : ZMod 5112677503)^((5112677503-1)/181031) ≠ 1 :=
      @power_ne_one 5112677503 5 ((5112677503-1)/181031) [false,true,false,false,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime523,h523,prime181031,h181031,True.intro⟩

theorem prime5112677861 : Nat.Prime 5112677861 := by
  apply prime_of_checked 5112677861 2 [2,2,5,41,47,53,2503] (by decide +kernel)
  · exact @power_one 5112677861 2 (5112677861-1) [false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112677861)^((5112677861-1)/2) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/2) [false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5112677861)^((5112677861-1)/5) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/5) [false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 5112677861)^((5112677861-1)/41) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/41) [false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 5112677861)^((5112677861-1)/47) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/47) [false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 5112677861)^((5112677861-1)/53) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/53) [false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2503 : (2 : ZMod 5112677861)^((5112677861-1)/2503) ≠ 1 :=
      @power_ne_one 5112677861 2 ((5112677861-1)/2503) [false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime41,h41,prime47,h47,prime53,h53,prime2503,h2503,True.intro⟩

theorem prime5112678029 : Nat.Prime 5112678029 := by
  apply prime_of_checked 5112678029 2 [2,2,1278169507] (by decide +kernel)
  · exact @power_one 5112678029 2 (5112678029-1) [false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112678029)^((5112678029-1)/2) ≠ 1 :=
      @power_ne_one 5112678029 2 ((5112678029-1)/2) [false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1278169507 : (2 : ZMod 5112678029)^((5112678029-1)/1278169507) ≠ 1 :=
      @power_ne_one 5112678029 2 ((5112678029-1)/1278169507) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1278169507,h1278169507,True.intro⟩

theorem prime5112678427 : Nat.Prime 5112678427 := by
  apply prime_of_checked 5112678427 2 [2,3,37,463,49741] (by decide +kernel)
  · exact @power_one 5112678427 2 (5112678427-1) [false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112678427)^((5112678427-1)/2) ≠ 1 :=
      @power_ne_one 5112678427 2 ((5112678427-1)/2) [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5112678427)^((5112678427-1)/3) ≠ 1 :=
      @power_ne_one 5112678427 2 ((5112678427-1)/3) [false,true,true,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 5112678427)^((5112678427-1)/37) ≠ 1 :=
      @power_ne_one 5112678427 2 ((5112678427-1)/37) [false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h463 : (2 : ZMod 5112678427)^((5112678427-1)/463) ≠ 1 :=
      @power_ne_one 5112678427 2 ((5112678427-1)/463) [false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49741 : (2 : ZMod 5112678427)^((5112678427-1)/49741) ≠ 1 :=
      @power_ne_one 5112678427 2 ((5112678427-1)/49741) [false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime37,h37,prime463,h463,prime49741,h49741,True.intro⟩

theorem prime5112678451 : Nat.Prime 5112678451 := by
  apply prime_of_checked 5112678451 2 [2,3,5,5,11,191,16223] (by decide +kernel)
  · exact @power_one 5112678451 2 (5112678451-1) [false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112678451)^((5112678451-1)/2) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/2) [true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5112678451)^((5112678451-1)/3) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/3) [false,true,true,false,false,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5112678451)^((5112678451-1)/5) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/5) [false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 5112678451)^((5112678451-1)/11) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/11) [false,true,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 5112678451)^((5112678451-1)/191) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/191) [false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16223 : (2 : ZMod 5112678451)^((5112678451-1)/16223) ≠ 1 :=
      @power_ne_one 5112678451 2 ((5112678451-1)/16223) [false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime11,h11,prime191,h191,prime16223,h16223,True.intro⟩

theorem prime5112678563 : Nat.Prime 5112678563 := by
  apply prime_of_checked 5112678563 2 [2,2556339281] (by decide +kernel)
  · exact @power_one 5112678563 2 (5112678563-1) [false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112678563)^((5112678563-1)/2) ≠ 1 :=
      @power_ne_one 5112678563 2 ((5112678563-1)/2) [true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2556339281 : (2 : ZMod 5112678563)^((5112678563-1)/2556339281) ≠ 1 :=
      @power_ne_one 5112678563 2 ((5112678563-1)/2556339281) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2556339281,h2556339281,True.intro⟩

theorem prime5112678799 : Nat.Prime 5112678799 := by
  apply prime_of_checked 5112678799 6 [2,3,3,3,5717,16561] (by decide +kernel)
  · exact @power_one 5112678799 6 (5112678799-1) [false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5112678799)^((5112678799-1)/2) ≠ 1 :=
      @power_ne_one 5112678799 6 ((5112678799-1)/2) [true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5112678799)^((5112678799-1)/3) ≠ 1 :=
      @power_ne_one 5112678799 6 ((5112678799-1)/3) [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5717 : (6 : ZMod 5112678799)^((5112678799-1)/5717) ≠ 1 :=
      @power_ne_one 5112678799 6 ((5112678799-1)/5717) [false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16561 : (6 : ZMod 5112678799)^((5112678799-1)/16561) ≠ 1 :=
      @power_ne_one 5112678799 6 ((5112678799-1)/16561) [false,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5717,h5717,prime16561,h16561,True.intro⟩

theorem prime5112678979 : Nat.Prime 5112678979 := by
  apply prime_of_checked 5112678979 2 [2,3,3,11,25821611] (by decide +kernel)
  · exact @power_one 5112678979 2 (5112678979-1) [false,true,false,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5112678979)^((5112678979-1)/2) ≠ 1 :=
      @power_ne_one 5112678979 2 ((5112678979-1)/2) [true,false,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5112678979)^((5112678979-1)/3) ≠ 1 :=
      @power_ne_one 5112678979 2 ((5112678979-1)/3) [false,true,true,false,true,false,false,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 5112678979)^((5112678979-1)/11) ≠ 1 :=
      @power_ne_one 5112678979 2 ((5112678979-1)/11) [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h25821611 : (2 : ZMod 5112678979)^((5112678979-1)/25821611) ≠ 1 :=
      @power_ne_one 5112678979 2 ((5112678979-1)/25821611) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime25821611,h25821611,True.intro⟩

theorem prime5112679031 : Nat.Prime 5112679031 := by
  apply prime_of_checked 5112679031 11 [2,5,19,31,353,2459] (by decide +kernel)
  · exact @power_one 5112679031 11 (5112679031-1) [false,true,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5112679031)^((5112679031-1)/2) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/2) [true,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 5112679031)^((5112679031-1)/5) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/5) [false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 5112679031)^((5112679031-1)/19) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/19) [false,true,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (11 : ZMod 5112679031)^((5112679031-1)/31) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/31) [false,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h353 : (11 : ZMod 5112679031)^((5112679031-1)/353) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/353) [false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2459 : (11 : ZMod 5112679031)^((5112679031-1)/2459) ≠ 1 :=
      @power_ne_one 5112679031 11 ((5112679031-1)/2459) [false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime19,h19,prime31,h31,prime353,h353,prime2459,h2459,True.intro⟩

end A154258.ThreePrime71503
