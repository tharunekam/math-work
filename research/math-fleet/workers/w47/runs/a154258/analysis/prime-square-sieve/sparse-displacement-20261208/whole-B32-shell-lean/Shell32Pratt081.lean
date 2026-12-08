import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.Shell32Pratt081

private theorem p2 : Nat.Prime 2 := by norm_num1

private theorem p3 : Nat.Prime 3 := by norm_num1

private theorem p5 : Nat.Prime 5 := by norm_num1

private theorem p167 : Nat.Prime 167 := by norm_num1

private theorem p13 : Nat.Prime 13 := by norm_num1

private theorem p53 : Nat.Prime 53 := by norm_num1

private theorem p20353 : Nat.Prime 20353 := by
  apply KernelPratt.prime_of_checked 20353 5 [2, 2, 2, 2, 2, 2, 2, 3, 53] (by decide +kernel)
  · exact @KernelPratt.power_one 20353 5 (20353 - 1) [false,false,false,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 20353) ^ ((20353 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 20353 5 ((20353 - 1) / 2) [false,false,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 20353) ^ ((20353 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 20353 5 ((20353 - 1) / 3) [false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 20353) ^ ((20353 - 1) / 53) ≠ 1 :=
      @KernelPratt.power_ne_one 20353 5 ((20353 - 1) / 53) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p2, h2, p2, h2, p2, h2, p2, h2, p2, h2, p3, h3, p53, h53, True.intro⟩

private theorem p19 : Nat.Prime 19 := by norm_num1

private theorem p1499 : Nat.Prime 1499 := by norm_num1

private theorem p56963 : Nat.Prime 56963 := by
  apply KernelPratt.prime_of_checked 56963 2 [2, 19, 1499] (by decide +kernel)
  · exact @KernelPratt.power_one 56963 2 (56963 - 1) [false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 56963) ^ ((56963 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 56963 2 ((56963 - 1) / 2) [true,false,false,false,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 56963) ^ ((56963 - 1) / 19) ≠ 1 :=
      @KernelPratt.power_ne_one 56963 2 ((56963 - 1) / 19) [false,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499 : (2 : ZMod 56963) ^ ((56963 - 1) / 1499) ≠ 1 :=
      @KernelPratt.power_ne_one 56963 2 ((56963 - 1) / 1499) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p19, h19, p1499, h1499, True.intro⟩

private theorem p301435664141 : Nat.Prime 301435664141 := by
  apply KernelPratt.prime_of_checked 301435664141 2 [2, 2, 5, 13, 20353, 56963] (by decide +kernel)
  · exact @KernelPratt.power_one 301435664141 2 (301435664141 - 1) [false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 301435664141) ^ ((301435664141 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 301435664141 2 ((301435664141 - 1) / 2) [false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 301435664141) ^ ((301435664141 - 1) / 5) ≠ 1 :=
      @KernelPratt.power_ne_one 301435664141 2 ((301435664141 - 1) / 5) [false,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 301435664141) ^ ((301435664141 - 1) / 13) ≠ 1 :=
      @KernelPratt.power_ne_one 301435664141 2 ((301435664141 - 1) / 13) [false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h20353 : (2 : ZMod 301435664141) ^ ((301435664141 - 1) / 20353) ≠ 1 :=
      @KernelPratt.power_ne_one 301435664141 2 ((301435664141 - 1) / 20353) [false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h56963 : (2 : ZMod 301435664141) ^ ((301435664141 - 1) / 56963) ≠ 1 :=
      @KernelPratt.power_ne_one 301435664141 2 ((301435664141 - 1) / 56963) [false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p5, h5, p13, h13, p20353, h20353, p56963, h56963, True.intro⟩

private theorem p1510192677346411 : Nat.Prime 1510192677346411 := by
  apply KernelPratt.prime_of_checked 1510192677346411 2 [2, 3, 5, 167, 301435664141] (by decide +kernel)
  · exact @KernelPratt.power_one 1510192677346411 2 (1510192677346411 - 1) [false,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1510192677346411) ^ ((1510192677346411 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 1510192677346411 2 ((1510192677346411 - 1) / 2) [true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1510192677346411) ^ ((1510192677346411 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 1510192677346411 2 ((1510192677346411 - 1) / 3) [false,true,true,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1510192677346411) ^ ((1510192677346411 - 1) / 5) ≠ 1 :=
      @KernelPratt.power_ne_one 1510192677346411 2 ((1510192677346411 - 1) / 5) [false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 1510192677346411) ^ ((1510192677346411 - 1) / 167) ≠ 1 :=
      @KernelPratt.power_ne_one 1510192677346411 2 ((1510192677346411 - 1) / 167) [false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h301435664141 : (2 : ZMod 1510192677346411) ^ ((1510192677346411 - 1) / 301435664141) ≠ 1 :=
      @KernelPratt.power_ne_one 1510192677346411 2 ((1510192677346411 - 1) / 301435664141) [false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p3, h3, p5, h5, p167, h167, p301435664141, h301435664141, True.intro⟩

theorem certified : Nat.Prime 1510192677346411 := p1510192677346411

#print axioms certified

end A154258.Shell32Pratt081
