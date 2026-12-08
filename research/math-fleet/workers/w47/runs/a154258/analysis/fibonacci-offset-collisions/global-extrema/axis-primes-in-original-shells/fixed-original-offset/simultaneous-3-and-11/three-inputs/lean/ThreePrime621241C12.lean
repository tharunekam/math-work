import Mathlib
import ThreePrime621241C11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime385933703039 : Nat.Prime 385933703039 := by
  apply prime_of_checked 385933703039 11 [2,13,89,151,1104517] (by decide +kernel)
  · exact @power_one 385933703039 11 (385933703039-1) [false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385933703039)^((385933703039-1)/2) ≠ 1 :=
      @power_ne_one 385933703039 11 ((385933703039-1)/2) [true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 385933703039)^((385933703039-1)/13) ≠ 1 :=
      @power_ne_one 385933703039 11 ((385933703039-1)/13) [false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (11 : ZMod 385933703039)^((385933703039-1)/89) ≠ 1 :=
      @power_ne_one 385933703039 11 ((385933703039-1)/89) [false,true,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (11 : ZMod 385933703039)^((385933703039-1)/151) ≠ 1 :=
      @power_ne_one 385933703039 11 ((385933703039-1)/151) [false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1104517 : (11 : ZMod 385933703039)^((385933703039-1)/1104517) ≠ 1 :=
      @power_ne_one 385933703039 11 ((385933703039-1)/1104517) [false,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime89,h89,prime151,h151,prime1104517,h1104517,True.intro⟩

theorem prime385934676041 : Nat.Prime 385934676041 := by
  apply prime_of_checked 385934676041 3 [2,2,2,5,37,260766673] (by decide +kernel)
  · exact @power_one 385934676041 3 (385934676041-1) [false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385934676041)^((385934676041-1)/2) ≠ 1 :=
      @power_ne_one 385934676041 3 ((385934676041-1)/2) [false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 385934676041)^((385934676041-1)/5) ≠ 1 :=
      @power_ne_one 385934676041 3 ((385934676041-1)/5) [false,false,false,true,false,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 385934676041)^((385934676041-1)/37) ≠ 1 :=
      @power_ne_one 385934676041 3 ((385934676041-1)/37) [false,false,false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h260766673 : (3 : ZMod 385934676041)^((385934676041-1)/260766673) ≠ 1 :=
      @power_ne_one 385934676041 3 ((385934676041-1)/260766673) [false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime37,h37,prime260766673,h260766673,True.intro⟩

theorem prime385934677157 : Nat.Prime 385934677157 := by
  apply prime_of_checked 385934677157 2 [2,2,7,23,11959,50111] (by decide +kernel)
  · exact @power_one 385934677157 2 (385934677157-1) [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385934677157)^((385934677157-1)/2) ≠ 1 :=
      @power_ne_one 385934677157 2 ((385934677157-1)/2) [false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385934677157)^((385934677157-1)/7) ≠ 1 :=
      @power_ne_one 385934677157 2 ((385934677157-1)/7) [false,false,true,true,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 385934677157)^((385934677157-1)/23) ≠ 1 :=
      @power_ne_one 385934677157 2 ((385934677157-1)/23) [false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11959 : (2 : ZMod 385934677157)^((385934677157-1)/11959) ≠ 1 :=
      @power_ne_one 385934677157 2 ((385934677157-1)/11959) [false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h50111 : (2 : ZMod 385934677157)^((385934677157-1)/50111) ≠ 1 :=
      @power_ne_one 385934677157 2 ((385934677157-1)/50111) [false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime23,h23,prime11959,h11959,prime50111,h50111,True.intro⟩

theorem prime385936713401 : Nat.Prime 385936713401 := by
  apply prime_of_checked 385936713401 3 [2,2,2,5,5,7,19,31,468029] (by decide +kernel)
  · exact @power_one 385936713401 3 (385936713401-1) [false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385936713401)^((385936713401-1)/2) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/2) [false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 385936713401)^((385936713401-1)/5) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/5) [false,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 385936713401)^((385936713401-1)/7) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/7) [false,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 385936713401)^((385936713401-1)/19) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/19) [false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 385936713401)^((385936713401-1)/31) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/31) [false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h468029 : (3 : ZMod 385936713401)^((385936713401-1)/468029) ≠ 1 :=
      @power_ne_one 385936713401 3 ((385936713401-1)/468029) [false,false,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime19,h19,prime31,h31,prime468029,h468029,True.intro⟩

theorem prime385936855481 : Nat.Prime 385936855481 := by
  apply prime_of_checked 385936855481 3 [2,2,2,5,11,877129217] (by decide +kernel)
  · exact @power_one 385936855481 3 (385936855481-1) [false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385936855481)^((385936855481-1)/2) ≠ 1 :=
      @power_ne_one 385936855481 3 ((385936855481-1)/2) [false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 385936855481)^((385936855481-1)/5) ≠ 1 :=
      @power_ne_one 385936855481 3 ((385936855481-1)/5) [false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 385936855481)^((385936855481-1)/11) ≠ 1 :=
      @power_ne_one 385936855481 3 ((385936855481-1)/11) [false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h877129217 : (3 : ZMod 385936855481)^((385936855481-1)/877129217) ≠ 1 :=
      @power_ne_one 385936855481 3 ((385936855481-1)/877129217) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime877129217,h877129217,True.intro⟩

theorem prime385937818753 : Nat.Prime 385937818753 := by
  apply prime_of_checked 385937818753 5 [2,2,2,2,2,2,2,3,15493,64871] (by decide +kernel)
  · exact @power_one 385937818753 5 (385937818753-1) [false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385937818753)^((385937818753-1)/2) ≠ 1 :=
      @power_ne_one 385937818753 5 ((385937818753-1)/2) [false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385937818753)^((385937818753-1)/3) ≠ 1 :=
      @power_ne_one 385937818753 5 ((385937818753-1)/3) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15493 : (5 : ZMod 385937818753)^((385937818753-1)/15493) ≠ 1 :=
      @power_ne_one 385937818753 5 ((385937818753-1)/15493) [false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h64871 : (5 : ZMod 385937818753)^((385937818753-1)/64871) ≠ 1 :=
      @power_ne_one 385937818753 5 ((385937818753-1)/64871) [false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime15493,h15493,prime64871,h64871,True.intro⟩

theorem prime385937829073 : Nat.Prime 385937829073 := by
  apply prime_of_checked 385937829073 5 [2,2,2,2,3,3,34499,77687] (by decide +kernel)
  · exact @power_one 385937829073 5 (385937829073-1) [false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385937829073)^((385937829073-1)/2) ≠ 1 :=
      @power_ne_one 385937829073 5 ((385937829073-1)/2) [false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385937829073)^((385937829073-1)/3) ≠ 1 :=
      @power_ne_one 385937829073 5 ((385937829073-1)/3) [false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h34499 : (5 : ZMod 385937829073)^((385937829073-1)/34499) ≠ 1 :=
      @power_ne_one 385937829073 5 ((385937829073-1)/34499) [false,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h77687 : (5 : ZMod 385937829073)^((385937829073-1)/77687) ≠ 1 :=
      @power_ne_one 385937829073 5 ((385937829073-1)/77687) [false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime34499,h34499,prime77687,h77687,True.intro⟩

theorem prime385937829089 : Nat.Prime 385937829089 := by
  apply prime_of_checked 385937829089 3 [2,2,2,2,2,7,127,13566431] (by decide +kernel)
  · exact @power_one 385937829089 3 (385937829089-1) [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385937829089)^((385937829089-1)/2) ≠ 1 :=
      @power_ne_one 385937829089 3 ((385937829089-1)/2) [false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 385937829089)^((385937829089-1)/7) ≠ 1 :=
      @power_ne_one 385937829089 3 ((385937829089-1)/7) [false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (3 : ZMod 385937829089)^((385937829089-1)/127) ≠ 1 :=
      @power_ne_one 385937829089 3 ((385937829089-1)/127) [false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13566431 : (3 : ZMod 385937829089)^((385937829089-1)/13566431) ≠ 1 :=
      @power_ne_one 385937829089 3 ((385937829089-1)/13566431) [false,false,false,false,false,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime127,h127,prime13566431,h13566431,True.intro⟩

theorem prime385938181039 : Nat.Prime 385938181039 := by
  apply prime_of_checked 385938181039 3 [2,3,14551,4420523] (by decide +kernel)
  · exact @power_one 385938181039 3 (385938181039-1) [false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385938181039)^((385938181039-1)/2) ≠ 1 :=
      @power_ne_one 385938181039 3 ((385938181039-1)/2) [true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385938181039)^((385938181039-1)/3) ≠ 1 :=
      @power_ne_one 385938181039 3 ((385938181039-1)/3) [false,true,false,true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14551 : (3 : ZMod 385938181039)^((385938181039-1)/14551) ≠ 1 :=
      @power_ne_one 385938181039 3 ((385938181039-1)/14551) [false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4420523 : (3 : ZMod 385938181039)^((385938181039-1)/4420523) ≠ 1 :=
      @power_ne_one 385938181039 3 ((385938181039-1)/4420523) [false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime14551,h14551,prime4420523,h4420523,True.intro⟩

theorem prime385939033811 : Nat.Prime 385939033811 := by
  apply prime_of_checked 385939033811 6 [2,5,11,127,27626273] (by decide +kernel)
  · exact @power_one 385939033811 6 (385939033811-1) [false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 385939033811)^((385939033811-1)/2) ≠ 1 :=
      @power_ne_one 385939033811 6 ((385939033811-1)/2) [true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 385939033811)^((385939033811-1)/5) ≠ 1 :=
      @power_ne_one 385939033811 6 ((385939033811-1)/5) [false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 385939033811)^((385939033811-1)/11) ≠ 1 :=
      @power_ne_one 385939033811 6 ((385939033811-1)/11) [false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (6 : ZMod 385939033811)^((385939033811-1)/127) ≠ 1 :=
      @power_ne_one 385939033811 6 ((385939033811-1)/127) [false,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h27626273 : (6 : ZMod 385939033811)^((385939033811-1)/27626273) ≠ 1 :=
      @power_ne_one 385939033811 6 ((385939033811-1)/27626273) [false,true,false,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime127,h127,prime27626273,h27626273,True.intro⟩

theorem prime385939394977 : Nat.Prime 385939394977 := by
  apply prime_of_checked 385939394977 5 [2,2,2,2,2,3,239,16820929] (by decide +kernel)
  · exact @power_one 385939394977 5 (385939394977-1) [false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385939394977)^((385939394977-1)/2) ≠ 1 :=
      @power_ne_one 385939394977 5 ((385939394977-1)/2) [false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385939394977)^((385939394977-1)/3) ≠ 1 :=
      @power_ne_one 385939394977 5 ((385939394977-1)/3) [false,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (5 : ZMod 385939394977)^((385939394977-1)/239) ≠ 1 :=
      @power_ne_one 385939394977 5 ((385939394977-1)/239) [false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16820929 : (5 : ZMod 385939394977)^((385939394977-1)/16820929) ≠ 1 :=
      @power_ne_one 385939394977 5 ((385939394977-1)/16820929) [false,false,false,false,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime239,h239,prime16820929,h16820929,True.intro⟩

theorem prime385939405931 : Nat.Prime 385939405931 := by
  apply prime_of_checked 385939405931 6 [2,5,13,349,719,11831] (by decide +kernel)
  · exact @power_one 385939405931 6 (385939405931-1) [false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 385939405931)^((385939405931-1)/2) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/2) [true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 385939405931)^((385939405931-1)/5) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/5) [false,true,false,false,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 385939405931)^((385939405931-1)/13) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/13) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h349 : (6 : ZMod 385939405931)^((385939405931-1)/349) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/349) [false,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (6 : ZMod 385939405931)^((385939405931-1)/719) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/719) [false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11831 : (6 : ZMod 385939405931)^((385939405931-1)/11831) ≠ 1 :=
      @power_ne_one 385939405931 6 ((385939405931-1)/11831) [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime349,h349,prime719,h719,prime11831,h11831,True.intro⟩

theorem prime385939540123 : Nat.Prime 385939540123 := by
  apply prime_of_checked 385939540123 3 [2,3,64323256687] (by decide +kernel)
  · exact @power_one 385939540123 3 (385939540123-1) [false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385939540123)^((385939540123-1)/2) ≠ 1 :=
      @power_ne_one 385939540123 3 ((385939540123-1)/2) [true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385939540123)^((385939540123-1)/3) ≠ 1 :=
      @power_ne_one 385939540123 3 ((385939540123-1)/3) [false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h64323256687 : (3 : ZMod 385939540123)^((385939540123-1)/64323256687) ≠ 1 :=
      @power_ne_one 385939540123 3 ((385939540123-1)/64323256687) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime64323256687,h64323256687,True.intro⟩

theorem prime385939845119 : Nat.Prime 385939845119 := by
  apply prime_of_checked 385939845119 11 [2,23,157,53439469] (by decide +kernel)
  · exact @power_one 385939845119 11 (385939845119-1) [false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385939845119)^((385939845119-1)/2) ≠ 1 :=
      @power_ne_one 385939845119 11 ((385939845119-1)/2) [true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 385939845119)^((385939845119-1)/23) ≠ 1 :=
      @power_ne_one 385939845119 11 ((385939845119-1)/23) [false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (11 : ZMod 385939845119)^((385939845119-1)/157) ≠ 1 :=
      @power_ne_one 385939845119 11 ((385939845119-1)/157) [false,true,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53439469 : (11 : ZMod 385939845119)^((385939845119-1)/53439469) ≠ 1 :=
      @power_ne_one 385939845119 11 ((385939845119-1)/53439469) [false,true,true,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime157,h157,prime53439469,h53439469,True.intro⟩

theorem prime385939864699 : Nat.Prime 385939864699 := by
  apply prime_of_checked 385939864699 2 [2,3,37,12211,142369] (by decide +kernel)
  · exact @power_one 385939864699 2 (385939864699-1) [false,true,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385939864699)^((385939864699-1)/2) ≠ 1 :=
      @power_ne_one 385939864699 2 ((385939864699-1)/2) [true,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385939864699)^((385939864699-1)/3) ≠ 1 :=
      @power_ne_one 385939864699 2 ((385939864699-1)/3) [false,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 385939864699)^((385939864699-1)/37) ≠ 1 :=
      @power_ne_one 385939864699 2 ((385939864699-1)/37) [false,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12211 : (2 : ZMod 385939864699)^((385939864699-1)/12211) ≠ 1 :=
      @power_ne_one 385939864699 2 ((385939864699-1)/12211) [false,true,true,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h142369 : (2 : ZMod 385939864699)^((385939864699-1)/142369) ≠ 1 :=
      @power_ne_one 385939864699 2 ((385939864699-1)/142369) [false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime37,h37,prime12211,h12211,prime142369,h142369,True.intro⟩

theorem prime385940007991 : Nat.Prime 385940007991 := by
  apply prime_of_checked 385940007991 13 [2,3,3,3,5,691,2068607] (by decide +kernel)
  · exact @power_one 385940007991 13 (385940007991-1) [false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 385940007991)^((385940007991-1)/2) ≠ 1 :=
      @power_ne_one 385940007991 13 ((385940007991-1)/2) [true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 385940007991)^((385940007991-1)/3) ≠ 1 :=
      @power_ne_one 385940007991 13 ((385940007991-1)/3) [false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 385940007991)^((385940007991-1)/5) ≠ 1 :=
      @power_ne_one 385940007991 13 ((385940007991-1)/5) [false,true,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h691 : (13 : ZMod 385940007991)^((385940007991-1)/691) ≠ 1 :=
      @power_ne_one 385940007991 13 ((385940007991-1)/691) [false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2068607 : (13 : ZMod 385940007991)^((385940007991-1)/2068607) ≠ 1 :=
      @power_ne_one 385940007991 13 ((385940007991-1)/2068607) [false,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime691,h691,prime2068607,h2068607,True.intro⟩

theorem prime385940175769 : Nat.Prime 385940175769 := by
  apply prime_of_checked 385940175769 13 [2,2,2,3,3,3,3,3,3,7,9453757] (by decide +kernel)
  · exact @power_one 385940175769 13 (385940175769-1) [false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 385940175769)^((385940175769-1)/2) ≠ 1 :=
      @power_ne_one 385940175769 13 ((385940175769-1)/2) [false,false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 385940175769)^((385940175769-1)/3) ≠ 1 :=
      @power_ne_one 385940175769 13 ((385940175769-1)/3) [false,false,false,true,false,false,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 385940175769)^((385940175769-1)/7) ≠ 1 :=
      @power_ne_one 385940175769 13 ((385940175769-1)/7) [false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9453757 : (13 : ZMod 385940175769)^((385940175769-1)/9453757) ≠ 1 :=
      @power_ne_one 385940175769 13 ((385940175769-1)/9453757) [false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime9453757,h9453757,True.intro⟩

theorem prime385940183641 : Nat.Prime 385940183641 := by
  apply prime_of_checked 385940183641 7 [2,2,2,3,5,11,317,922331] (by decide +kernel)
  · exact @power_one 385940183641 7 (385940183641-1) [false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 385940183641)^((385940183641-1)/2) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/2) [false,false,true,true,false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 385940183641)^((385940183641-1)/3) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/3) [false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 385940183641)^((385940183641-1)/5) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/5) [false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 385940183641)^((385940183641-1)/11) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/11) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (7 : ZMod 385940183641)^((385940183641-1)/317) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/317) [false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h922331 : (7 : ZMod 385940183641)^((385940183641-1)/922331) ≠ 1 :=
      @power_ne_one 385940183641 7 ((385940183641-1)/922331) [false,false,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime317,h317,prime922331,h922331,True.intro⟩

theorem prime385940258687 : Nat.Prime 385940258687 := by
  apply prime_of_checked 385940258687 5 [2,17,19,3617,165173] (by decide +kernel)
  · exact @power_one 385940258687 5 (385940258687-1) [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385940258687)^((385940258687-1)/2) ≠ 1 :=
      @power_ne_one 385940258687 5 ((385940258687-1)/2) [true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 385940258687)^((385940258687-1)/17) ≠ 1 :=
      @power_ne_one 385940258687 5 ((385940258687-1)/17) [false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 385940258687)^((385940258687-1)/19) ≠ 1 :=
      @power_ne_one 385940258687 5 ((385940258687-1)/19) [false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3617 : (5 : ZMod 385940258687)^((385940258687-1)/3617) ≠ 1 :=
      @power_ne_one 385940258687 5 ((385940258687-1)/3617) [false,true,true,true,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h165173 : (5 : ZMod 385940258687)^((385940258687-1)/165173) ≠ 1 :=
      @power_ne_one 385940258687 5 ((385940258687-1)/165173) [false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime19,h19,prime3617,h3617,prime165173,h165173,True.intro⟩

theorem prime385940323211 : Nat.Prime 385940323211 := by
  apply prime_of_checked 385940323211 6 [2,5,13,19,1031,151553] (by decide +kernel)
  · exact @power_one 385940323211 6 (385940323211-1) [false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 385940323211)^((385940323211-1)/2) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/2) [true,false,true,false,false,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 385940323211)^((385940323211-1)/5) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/5) [false,true,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 385940323211)^((385940323211-1)/13) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/13) [false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 385940323211)^((385940323211-1)/19) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/19) [false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1031 : (6 : ZMod 385940323211)^((385940323211-1)/1031) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/1031) [false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151553 : (6 : ZMod 385940323211)^((385940323211-1)/151553) ≠ 1 :=
      @power_ne_one 385940323211 6 ((385940323211-1)/151553) [false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime19,h19,prime1031,h1031,prime151553,h151553,True.intro⟩

theorem prime385940333699 : Nat.Prime 385940333699 := by
  apply prime_of_checked 385940333699 2 [2,19,3733,2720687] (by decide +kernel)
  · exact @power_one 385940333699 2 (385940333699-1) [false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940333699)^((385940333699-1)/2) ≠ 1 :=
      @power_ne_one 385940333699 2 ((385940333699-1)/2) [true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 385940333699)^((385940333699-1)/19) ≠ 1 :=
      @power_ne_one 385940333699 2 ((385940333699-1)/19) [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3733 : (2 : ZMod 385940333699)^((385940333699-1)/3733) ≠ 1 :=
      @power_ne_one 385940333699 2 ((385940333699-1)/3733) [false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2720687 : (2 : ZMod 385940333699)^((385940333699-1)/2720687) ≠ 1 :=
      @power_ne_one 385940333699 2 ((385940333699-1)/2720687) [false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime3733,h3733,prime2720687,h2720687,True.intro⟩

theorem prime385940333731 : Nat.Prime 385940333731 := by
  apply prime_of_checked 385940333731 15 [2,3,5,7,23,29,313,8803] (by decide +kernel)
  · exact @power_one 385940333731 15 (385940333731-1) [false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 385940333731)^((385940333731-1)/2) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/2) [true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 385940333731)^((385940333731-1)/3) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/3) [false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 385940333731)^((385940333731-1)/5) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/5) [false,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 385940333731)^((385940333731-1)/7) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/7) [false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (15 : ZMod 385940333731)^((385940333731-1)/23) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/23) [false,true,true,true,false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (15 : ZMod 385940333731)^((385940333731-1)/29) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/29) [false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h313 : (15 : ZMod 385940333731)^((385940333731-1)/313) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/313) [false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8803 : (15 : ZMod 385940333731)^((385940333731-1)/8803) ≠ 1 :=
      @power_ne_one 385940333731 15 ((385940333731-1)/8803) [false,true,true,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime23,h23,prime29,h29,prime313,h313,prime8803,h8803,True.intro⟩

theorem prime385940358361 : Nat.Prime 385940358361 := by
  apply prime_of_checked 385940358361 7 [2,2,2,3,3,5,19,56424029] (by decide +kernel)
  · exact @power_one 385940358361 7 (385940358361-1) [false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 385940358361)^((385940358361-1)/2) ≠ 1 :=
      @power_ne_one 385940358361 7 ((385940358361-1)/2) [false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 385940358361)^((385940358361-1)/3) ≠ 1 :=
      @power_ne_one 385940358361 7 ((385940358361-1)/3) [false,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 385940358361)^((385940358361-1)/5) ≠ 1 :=
      @power_ne_one 385940358361 7 ((385940358361-1)/5) [false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 385940358361)^((385940358361-1)/19) ≠ 1 :=
      @power_ne_one 385940358361 7 ((385940358361-1)/19) [false,false,false,true,false,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h56424029 : (7 : ZMod 385940358361)^((385940358361-1)/56424029) ≠ 1 :=
      @power_ne_one 385940358361 7 ((385940358361-1)/56424029) [false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,prime56424029,h56424029,True.intro⟩

theorem prime385940362393 : Nat.Prime 385940362393 := by
  apply prime_of_checked 385940362393 7 [2,2,2,3,3,3,3,3,3,3,13,71,23899] (by decide +kernel)
  · exact @power_one 385940362393 7 (385940362393-1) [false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 385940362393)^((385940362393-1)/2) ≠ 1 :=
      @power_ne_one 385940362393 7 ((385940362393-1)/2) [false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 385940362393)^((385940362393-1)/3) ≠ 1 :=
      @power_ne_one 385940362393 7 ((385940362393-1)/3) [false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 385940362393)^((385940362393-1)/13) ≠ 1 :=
      @power_ne_one 385940362393 7 ((385940362393-1)/13) [false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (7 : ZMod 385940362393)^((385940362393-1)/71) ≠ 1 :=
      @power_ne_one 385940362393 7 ((385940362393-1)/71) [false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23899 : (7 : ZMod 385940362393)^((385940362393-1)/23899) ≠ 1 :=
      @power_ne_one 385940362393 7 ((385940362393-1)/23899) [false,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime13,h13,prime71,h71,prime23899,h23899,True.intro⟩

theorem prime385940366113 : Nat.Prime 385940366113 := by
  apply prime_of_checked 385940366113 5 [2,2,2,2,2,3,7,19,89,339631] (by decide +kernel)
  · exact @power_one 385940366113 5 (385940366113-1) [false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385940366113)^((385940366113-1)/2) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/2) [false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385940366113)^((385940366113-1)/3) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/3) [false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 385940366113)^((385940366113-1)/7) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/7) [false,false,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 385940366113)^((385940366113-1)/19) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/19) [false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (5 : ZMod 385940366113)^((385940366113-1)/89) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/89) [false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h339631 : (5 : ZMod 385940366113)^((385940366113-1)/339631) ≠ 1 :=
      @power_ne_one 385940366113 5 ((385940366113-1)/339631) [false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime19,h19,prime89,h89,prime339631,h339631,True.intro⟩

theorem prime385940368721 : Nat.Prime 385940368721 := by
  apply prime_of_checked 385940368721 11 [2,2,2,2,5,1021,4725029] (by decide +kernel)
  · exact @power_one 385940368721 11 (385940368721-1) [false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385940368721)^((385940368721-1)/2) ≠ 1 :=
      @power_ne_one 385940368721 11 ((385940368721-1)/2) [false,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 385940368721)^((385940368721-1)/5) ≠ 1 :=
      @power_ne_one 385940368721 11 ((385940368721-1)/5) [false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1021 : (11 : ZMod 385940368721)^((385940368721-1)/1021) ≠ 1 :=
      @power_ne_one 385940368721 11 ((385940368721-1)/1021) [false,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4725029 : (11 : ZMod 385940368721)^((385940368721-1)/4725029) ≠ 1 :=
      @power_ne_one 385940368721 11 ((385940368721-1)/4725029) [false,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime1021,h1021,prime4725029,h4725029,True.intro⟩

theorem prime385940369153 : Nat.Prime 385940369153 := by
  apply prime_of_checked 385940369153 3 [2,2,2,2,2,2,2,2,13,17,19,47,7639] (by decide +kernel)
  · exact @power_one 385940369153 3 (385940369153-1) [false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385940369153)^((385940369153-1)/2) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/2) [false,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 385940369153)^((385940369153-1)/13) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/13) [false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 385940369153)^((385940369153-1)/17) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/17) [false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 385940369153)^((385940369153-1)/19) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/19) [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 385940369153)^((385940369153-1)/47) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/47) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7639 : (3 : ZMod 385940369153)^((385940369153-1)/7639) ≠ 1 :=
      @power_ne_one 385940369153 3 ((385940369153-1)/7639) [false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime17,h17,prime19,h19,prime47,h47,prime7639,h7639,True.intro⟩

theorem prime385940372171 : Nat.Prime 385940372171 := by
  apply prime_of_checked 385940372171 6 [2,5,38594037217] (by decide +kernel)
  · exact @power_one 385940372171 6 (385940372171-1) [false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 385940372171)^((385940372171-1)/2) ≠ 1 :=
      @power_ne_one 385940372171 6 ((385940372171-1)/2) [true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 385940372171)^((385940372171-1)/5) ≠ 1 :=
      @power_ne_one 385940372171 6 ((385940372171-1)/5) [false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38594037217 : (6 : ZMod 385940372171)^((385940372171-1)/38594037217) ≠ 1 :=
      @power_ne_one 385940372171 6 ((385940372171-1)/38594037217) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime38594037217,h38594037217,True.intro⟩

theorem prime385940373323 : Nat.Prime 385940373323 := by
  apply prime_of_checked 385940373323 2 [2,7,31,889263533] (by decide +kernel)
  · exact @power_one 385940373323 2 (385940373323-1) [false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940373323)^((385940373323-1)/2) ≠ 1 :=
      @power_ne_one 385940373323 2 ((385940373323-1)/2) [true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385940373323)^((385940373323-1)/7) ≠ 1 :=
      @power_ne_one 385940373323 2 ((385940373323-1)/7) [false,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 385940373323)^((385940373323-1)/31) ≠ 1 :=
      @power_ne_one 385940373323 2 ((385940373323-1)/31) [false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h889263533 : (2 : ZMod 385940373323)^((385940373323-1)/889263533) ≠ 1 :=
      @power_ne_one 385940373323 2 ((385940373323-1)/889263533) [false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime31,h31,prime889263533,h889263533,True.intro⟩

theorem prime385940374483 : Nat.Prime 385940374483 := by
  apply prime_of_checked 385940374483 2 [2,3,13,4947953519] (by decide +kernel)
  · exact @power_one 385940374483 2 (385940374483-1) [false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940374483)^((385940374483-1)/2) ≠ 1 :=
      @power_ne_one 385940374483 2 ((385940374483-1)/2) [true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385940374483)^((385940374483-1)/3) ≠ 1 :=
      @power_ne_one 385940374483 2 ((385940374483-1)/3) [false,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 385940374483)^((385940374483-1)/13) ≠ 1 :=
      @power_ne_one 385940374483 2 ((385940374483-1)/13) [false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4947953519 : (2 : ZMod 385940374483)^((385940374483-1)/4947953519) ≠ 1 :=
      @power_ne_one 385940374483 2 ((385940374483-1)/4947953519) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime4947953519,h4947953519,True.intro⟩

theorem prime385940377331 : Nat.Prime 385940377331 := by
  apply prime_of_checked 385940377331 2 [2,5,47,821149739] (by decide +kernel)
  · exact @power_one 385940377331 2 (385940377331-1) [false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940377331)^((385940377331-1)/2) ≠ 1 :=
      @power_ne_one 385940377331 2 ((385940377331-1)/2) [true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385940377331)^((385940377331-1)/5) ≠ 1 :=
      @power_ne_one 385940377331 2 ((385940377331-1)/5) [false,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 385940377331)^((385940377331-1)/47) ≠ 1 :=
      @power_ne_one 385940377331 2 ((385940377331-1)/47) [false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h821149739 : (2 : ZMod 385940377331)^((385940377331-1)/821149739) ≠ 1 :=
      @power_ne_one 385940377331 2 ((385940377331-1)/821149739) [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime47,h47,prime821149739,h821149739,True.intro⟩

theorem prime385940377483 : Nat.Prime 385940377483 := by
  apply prime_of_checked 385940377483 2 [2,3,11,17,173,1988297] (by decide +kernel)
  · exact @power_one 385940377483 2 (385940377483-1) [false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940377483)^((385940377483-1)/2) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/2) [true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385940377483)^((385940377483-1)/3) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/3) [false,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 385940377483)^((385940377483-1)/11) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/11) [false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 385940377483)^((385940377483-1)/17) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/17) [false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 385940377483)^((385940377483-1)/173) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/173) [false,true,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1988297 : (2 : ZMod 385940377483)^((385940377483-1)/1988297) ≠ 1 :=
      @power_ne_one 385940377483 2 ((385940377483-1)/1988297) [false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime17,h17,prime173,h173,prime1988297,h1988297,True.intro⟩

theorem prime385940378491 : Nat.Prime 385940378491 := by
  apply prime_of_checked 385940378491 2 [2,3,5,12864679283] (by decide +kernel)
  · exact @power_one 385940378491 2 (385940378491-1) [false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385940378491)^((385940378491-1)/2) ≠ 1 :=
      @power_ne_one 385940378491 2 ((385940378491-1)/2) [true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385940378491)^((385940378491-1)/3) ≠ 1 :=
      @power_ne_one 385940378491 2 ((385940378491-1)/3) [false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385940378491)^((385940378491-1)/5) ≠ 1 :=
      @power_ne_one 385940378491 2 ((385940378491-1)/5) [false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12864679283 : (2 : ZMod 385940378491)^((385940378491-1)/12864679283) ≠ 1 :=
      @power_ne_one 385940378491 2 ((385940378491-1)/12864679283) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime12864679283,h12864679283,True.intro⟩

theorem prime385940379313 : Nat.Prime 385940379313 := by
  apply prime_of_checked 385940379313 5 [2,2,2,2,3,3,149,17987527] (by decide +kernel)
  · exact @power_one 385940379313 5 (385940379313-1) [false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385940379313)^((385940379313-1)/2) ≠ 1 :=
      @power_ne_one 385940379313 5 ((385940379313-1)/2) [false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385940379313)^((385940379313-1)/3) ≠ 1 :=
      @power_ne_one 385940379313 5 ((385940379313-1)/3) [false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (5 : ZMod 385940379313)^((385940379313-1)/149) ≠ 1 :=
      @power_ne_one 385940379313 5 ((385940379313-1)/149) [false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17987527 : (5 : ZMod 385940379313)^((385940379313-1)/17987527) ≠ 1 :=
      @power_ne_one 385940379313 5 ((385940379313-1)/17987527) [false,false,false,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime149,h149,prime17987527,h17987527,True.intro⟩

theorem prime385940379871 : Nat.Prime 385940379871 := by
  apply prime_of_checked 385940379871 3 [2,3,3,5,109,131,300317] (by decide +kernel)
  · exact @power_one 385940379871 3 (385940379871-1) [false,true,true,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385940379871)^((385940379871-1)/2) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/2) [true,true,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385940379871)^((385940379871-1)/3) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/3) [false,true,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 385940379871)^((385940379871-1)/5) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/5) [false,true,true,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 385940379871)^((385940379871-1)/109) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/109) [false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 385940379871)^((385940379871-1)/131) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/131) [false,true,false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h300317 : (3 : ZMod 385940379871)^((385940379871-1)/300317) ≠ 1 :=
      @power_ne_one 385940379871 3 ((385940379871-1)/300317) [false,true,true,false,true,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime109,h109,prime131,h131,prime300317,h300317,True.intro⟩

end A154258.ThreePrime621241
