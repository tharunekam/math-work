import Mathlib
import SharpPrime13

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p7528884371 : Nat.Prime 7528884371 := by
  apply A154258.KernelPratt.prime_of_checked 7528884371 2 [2,5,7,107555491] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7528884371 2 (7528884371-1) [false,true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7528884371) ^ ((7528884371-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7528884371 2 ((7528884371-1)/2) [true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 7528884371) ^ ((7528884371-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7528884371 2 ((7528884371-1)/5) [false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7528884371) ^ ((7528884371-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7528884371 2 ((7528884371-1)/7) [false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107555491 : (2 : ZMod 7528884371) ^ ((7528884371-1)/107555491) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7528884371 2 ((7528884371-1)/107555491) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p7,h7,p107555491,h107555491,True.intro⟩

theorem p15057768743 : Nat.Prime 15057768743 := by
  apply A154258.KernelPratt.prime_of_checked 15057768743 5 [2,7528884371] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 15057768743 5 (15057768743-1) [false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15057768743) ^ ((15057768743-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15057768743 5 ((15057768743-1)/2) [true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7528884371 : (5 : ZMod 15057768743) ^ ((15057768743-1)/7528884371) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15057768743 5 ((15057768743-1)/7528884371) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7528884371,h7528884371,True.intro⟩

theorem p66614157749 : Nat.Prime 66614157749 := by
  apply A154258.KernelPratt.prime_of_checked 66614157749 2 [2,2,277,563,106787] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 66614157749 2 (66614157749-1) [false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 66614157749) ^ ((66614157749-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66614157749 2 ((66614157749-1)/2) [false,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h277 : (2 : ZMod 66614157749) ^ ((66614157749-1)/277) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66614157749 2 ((66614157749-1)/277) [false,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h563 : (2 : ZMod 66614157749) ^ ((66614157749-1)/563) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66614157749 2 ((66614157749-1)/563) [false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h106787 : (2 : ZMod 66614157749) ^ ((66614157749-1)/106787) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66614157749 2 ((66614157749-1)/106787) [false,false,true,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p277,h277,p563,h563,p106787,h106787,True.intro⟩

theorem p182717648723 : Nat.Prime 182717648723 := by
  apply A154258.KernelPratt.prime_of_checked 182717648723 2 [2,7,1009,12934847] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 182717648723 2 (182717648723-1) [false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 182717648723) ^ ((182717648723-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 182717648723 2 ((182717648723-1)/2) [true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 182717648723) ^ ((182717648723-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 182717648723 2 ((182717648723-1)/7) [false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (2 : ZMod 182717648723) ^ ((182717648723-1)/1009) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 182717648723 2 ((182717648723-1)/1009) [false,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12934847 : (2 : ZMod 182717648723) ^ ((182717648723-1)/12934847) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 182717648723 2 ((182717648723-1)/12934847) [false,true,true,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p1009,h1009,p12934847,h12934847,True.intro⟩

theorem p192839283251 : Nat.Prime 192839283251 := by
  apply A154258.KernelPratt.prime_of_checked 192839283251 2 [2,5,5,5,17,45373949] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 192839283251 2 (192839283251-1) [false,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 192839283251) ^ ((192839283251-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192839283251 2 ((192839283251-1)/2) [true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 192839283251) ^ ((192839283251-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192839283251 2 ((192839283251-1)/5) [false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 192839283251) ^ ((192839283251-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192839283251 2 ((192839283251-1)/17) [false,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45373949 : (2 : ZMod 192839283251) ^ ((192839283251-1)/45373949) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192839283251 2 ((192839283251-1)/45373949) [false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p5,h5,p5,h5,p17,h17,p45373949,h45373949,True.intro⟩

theorem p267107007439 : Nat.Prime 267107007439 := by
  apply A154258.KernelPratt.prime_of_checked 267107007439 3 [2,3,3,1019,14562589] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 267107007439 3 (267107007439-1) [false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 267107007439) ^ ((267107007439-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 267107007439 3 ((267107007439-1)/2) [true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 267107007439) ^ ((267107007439-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 267107007439 3 ((267107007439-1)/3) [false,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1019 : (3 : ZMod 267107007439) ^ ((267107007439-1)/1019) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 267107007439 3 ((267107007439-1)/1019) [false,true,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14562589 : (3 : ZMod 267107007439) ^ ((267107007439-1)/14562589) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 267107007439 3 ((267107007439-1)/14562589) [false,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p1019,h1019,p14562589,h14562589,True.intro⟩

theorem p310623338527 : Nat.Prime 310623338527 := by
  apply A154258.KernelPratt.prime_of_checked 310623338527 5 [2,3,79,113,5799323] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 310623338527 5 (310623338527-1) [false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 310623338527) ^ ((310623338527-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 310623338527 5 ((310623338527-1)/2) [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 310623338527) ^ ((310623338527-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 310623338527 5 ((310623338527-1)/3) [false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 310623338527) ^ ((310623338527-1)/79) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 310623338527 5 ((310623338527-1)/79) [false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 310623338527) ^ ((310623338527-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 310623338527 5 ((310623338527-1)/113) [false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5799323 : (5 : ZMod 310623338527) ^ ((310623338527-1)/5799323) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 310623338527 5 ((310623338527-1)/5799323) [false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p79,h79,p113,h113,p5799323,h5799323,True.intro⟩

theorem p603223648801 : Nat.Prime 603223648801 := by
  apply A154258.KernelPratt.prime_of_checked 603223648801 26 [2,2,2,2,2,3,5,5,251343187] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 603223648801 26 (603223648801-1) [false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (26 : ZMod 603223648801) ^ ((603223648801-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 603223648801 26 ((603223648801-1)/2) [false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (26 : ZMod 603223648801) ^ ((603223648801-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 603223648801 26 ((603223648801-1)/3) [false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (26 : ZMod 603223648801) ^ ((603223648801-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 603223648801 26 ((603223648801-1)/5) [false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251343187 : (26 : ZMod 603223648801) ^ ((603223648801-1)/251343187) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 603223648801 26 ((603223648801-1)/251343187) [false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p5,h5,p5,h5,p251343187,h251343187,True.intro⟩

theorem p2282928121259 : Nat.Prime 2282928121259 := by
  apply A154258.KernelPratt.prime_of_checked 2282928121259 2 [2,37,85751,359767] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2282928121259 2 (2282928121259-1) [false,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2282928121259) ^ ((2282928121259-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2282928121259 2 ((2282928121259-1)/2) [true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2282928121259) ^ ((2282928121259-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2282928121259 2 ((2282928121259-1)/37) [false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h85751 : (2 : ZMod 2282928121259) ^ ((2282928121259-1)/85751) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2282928121259 2 ((2282928121259-1)/85751) [false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h359767 : (2 : ZMod 2282928121259) ^ ((2282928121259-1)/359767) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2282928121259 2 ((2282928121259-1)/359767) [false,true,true,false,false,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p37,h37,p85751,h85751,p359767,h359767,True.intro⟩

theorem p3106233385271 : Nat.Prime 3106233385271 := by
  apply A154258.KernelPratt.prime_of_checked 3106233385271 11 [2,5,310623338527] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3106233385271 11 (3106233385271-1) [false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 3106233385271) ^ ((3106233385271-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3106233385271 11 ((3106233385271-1)/2) [true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 3106233385271) ^ ((3106233385271-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3106233385271 11 ((3106233385271-1)/5) [false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h310623338527 : (11 : ZMod 3106233385271) ^ ((3106233385271-1)/310623338527) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3106233385271 11 ((3106233385271-1)/310623338527) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p310623338527,h310623338527,True.intro⟩

theorem p6528187459403 : Nat.Prime 6528187459403 := by
  apply A154258.KernelPratt.prime_of_checked 6528187459403 5 [2,7,7,66614157749] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6528187459403 5 (6528187459403-1) [false,true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6528187459403) ^ ((6528187459403-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6528187459403 5 ((6528187459403-1)/2) [true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 6528187459403) ^ ((6528187459403-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6528187459403 5 ((6528187459403-1)/7) [false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h66614157749 : (5 : ZMod 6528187459403) ^ ((6528187459403-1)/66614157749) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6528187459403 5 ((6528187459403-1)/66614157749) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p7,h7,p66614157749,h66614157749,True.intro⟩

theorem p7373224059043 : Nat.Prime 7373224059043 := by
  apply A154258.KernelPratt.prime_of_checked 7373224059043 2 [2,3,113,35201,308939] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7373224059043 2 (7373224059043-1) [false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7373224059043) ^ ((7373224059043-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7373224059043 2 ((7373224059043-1)/2) [true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7373224059043) ^ ((7373224059043-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7373224059043 2 ((7373224059043-1)/3) [false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 7373224059043) ^ ((7373224059043-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7373224059043 2 ((7373224059043-1)/113) [false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h35201 : (2 : ZMod 7373224059043) ^ ((7373224059043-1)/35201) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7373224059043 2 ((7373224059043-1)/35201) [false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h308939 : (2 : ZMod 7373224059043) ^ ((7373224059043-1)/308939) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7373224059043 2 ((7373224059043-1)/308939) [false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p113,h113,p35201,h35201,p308939,h308939,True.intro⟩

theorem p58834515230863 : Nat.Prime 58834515230863 := by
  apply A154258.KernelPratt.prime_of_checked 58834515230863 6 [2,3,7,30881,45361931] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 58834515230863 6 (58834515230863-1) [false,true,true,true,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 58834515230863) ^ ((58834515230863-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 58834515230863 6 ((58834515230863-1)/2) [true,true,true,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 58834515230863) ^ ((58834515230863-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 58834515230863 6 ((58834515230863-1)/3) [false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 58834515230863) ^ ((58834515230863-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 58834515230863 6 ((58834515230863-1)/7) [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h30881 : (6 : ZMod 58834515230863) ^ ((58834515230863-1)/30881) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 58834515230863 6 ((58834515230863-1)/30881) [false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h45361931 : (6 : ZMod 58834515230863) ^ ((58834515230863-1)/45361931) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 58834515230863 6 ((58834515230863-1)/45361931) [false,true,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p7,h7,p30881,h30881,p45361931,h45361931,True.intro⟩

theorem p193883830334869 : Nat.Prime 193883830334869 := by
  apply A154258.KernelPratt.prime_of_checked 193883830334869 2 [2,2,3,29,37,15057768743] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 193883830334869 2 (193883830334869-1) [false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 193883830334869) ^ ((193883830334869-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193883830334869 2 ((193883830334869-1)/2) [false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 193883830334869) ^ ((193883830334869-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193883830334869 2 ((193883830334869-1)/3) [false,false,true,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 193883830334869) ^ ((193883830334869-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193883830334869 2 ((193883830334869-1)/29) [false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 193883830334869) ^ ((193883830334869-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193883830334869 2 ((193883830334869-1)/37) [false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15057768743 : (2 : ZMod 193883830334869) ^ ((193883830334869-1)/15057768743) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193883830334869 2 ((193883830334869-1)/15057768743) [false,false,true,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p29,h29,p37,h37,p15057768743,h15057768743,True.intro⟩

theorem p287240248213733 : Nat.Prime 287240248213733 := by
  apply A154258.KernelPratt.prime_of_checked 287240248213733 2 [2,2,11,6528187459403] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 287240248213733 2 (287240248213733-1) [false,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 287240248213733) ^ ((287240248213733-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 287240248213733 2 ((287240248213733-1)/2) [false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 287240248213733) ^ ((287240248213733-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 287240248213733 2 ((287240248213733-1)/11) [false,false,true,true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6528187459403 : (2 : ZMod 287240248213733) ^ ((287240248213733-1)/6528187459403) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 287240248213733 2 ((287240248213733-1)/6528187459403) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p6528187459403,h6528187459403,True.intro⟩

end A154258.SharpPrimes
