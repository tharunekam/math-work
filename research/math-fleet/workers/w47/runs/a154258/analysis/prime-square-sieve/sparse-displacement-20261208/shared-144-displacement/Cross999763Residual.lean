import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.Cross999763Residual

private theorem p2 : Nat.Prime 2 := by norm_num1

private theorem p3 : Nat.Prime 3 := by norm_num1

private theorem p7 : Nat.Prime 7 := by norm_num1

private theorem p433 : Nat.Prime 433 := by
  apply KernelPratt.prime_of_checked 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide +kernel)
  · exact @KernelPratt.power_one 433 5 (433 - 1) [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 433) ^ ((433 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 433 5 ((433 - 1) / 2) [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 433) ^ ((433 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 433 5 ((433 - 1) / 3) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p2, h2, p2, h2, p3, h3, p3, h3, p3, h3, True.intro⟩

private theorem p109 : Nat.Prime 109 := by norm_num1

private theorem p5 : Nat.Prime 5 := by norm_num1

private theorem p2251 : Nat.Prime 2251 := by
  apply KernelPratt.prime_of_checked 2251 7 [2, 3, 3, 5, 5, 5] (by decide +kernel)
  · exact @KernelPratt.power_one 2251 7 (2251 - 1) [false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2251) ^ ((2251 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 2251 7 ((2251 - 1) / 2) [true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2251) ^ ((2251 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 2251 7 ((2251 - 1) / 3) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2251) ^ ((2251 - 1) / 5) ≠ 1 :=
      @KernelPratt.power_ne_one 2251 7 ((2251 - 1) / 5) [false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p3, h3, p3, h3, p5, h5, p5, h5, p5, h5, True.intro⟩

private theorem p63029 : Nat.Prime 63029 := by
  apply KernelPratt.prime_of_checked 63029 2 [2, 2, 7, 2251] (by decide +kernel)
  · exact @KernelPratt.power_one 63029 2 (63029 - 1) [false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 63029) ^ ((63029 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 63029 2 ((63029 - 1) / 2) [false,true,false,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 63029) ^ ((63029 - 1) / 7) ≠ 1 :=
      @KernelPratt.power_ne_one 63029 2 ((63029 - 1) / 7) [false,false,true,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2251 : (2 : ZMod 63029) ^ ((63029 - 1) / 2251) ≠ 1 :=
      @KernelPratt.power_ne_one 63029 2 ((63029 - 1) / 2251) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p7, h7, p2251, h2251, True.intro⟩

private theorem p13740323 : Nat.Prime 13740323 := by
  apply KernelPratt.prime_of_checked 13740323 2 [2, 109, 63029] (by decide +kernel)
  · exact @KernelPratt.power_one 13740323 2 (13740323 - 1) [false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13740323) ^ ((13740323 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 13740323 2 ((13740323 - 1) / 2) [true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 13740323) ^ ((13740323 - 1) / 109) ≠ 1 :=
      @KernelPratt.power_ne_one 13740323 2 ((13740323 - 1) / 109) [false,true,false,true,false,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h63029 : (2 : ZMod 13740323) ^ ((13740323 - 1) / 63029) ≠ 1 :=
      @KernelPratt.power_ne_one 13740323 2 ((13740323 - 1) / 63029) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p109, h109, p63029, h63029, True.intro⟩

private theorem p999526056313 : Nat.Prime 999526056313 := by
  apply KernelPratt.prime_of_checked 999526056313 5 [2, 2, 2, 3, 7, 433, 13740323] (by decide +kernel)
  · exact @KernelPratt.power_one 999526056313 5 (999526056313 - 1) [false,false,false,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 999526056313) ^ ((999526056313 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 999526056313 5 ((999526056313 - 1) / 2) [false,false,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 999526056313) ^ ((999526056313 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 999526056313 5 ((999526056313 - 1) / 3) [false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 999526056313) ^ ((999526056313 - 1) / 7) ≠ 1 :=
      @KernelPratt.power_ne_one 999526056313 5 ((999526056313 - 1) / 7) [false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h433 : (5 : ZMod 999526056313) ^ ((999526056313 - 1) / 433) ≠ 1 :=
      @KernelPratt.power_ne_one 999526056313 5 ((999526056313 - 1) / 433) [false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13740323 : (5 : ZMod 999526056313) ^ ((999526056313 - 1) / 13740323) ≠ 1 :=
      @KernelPratt.power_ne_one 999526056313 5 ((999526056313 - 1) / 13740323) [false,false,false,true,false,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p2, h2, p3, h3, p7, h7, p433, h433, p13740323, h13740323, True.intro⟩

theorem certified : Nat.Prime 999526056313 := p999526056313

#print axioms certified

end A154258.Cross999763Residual
