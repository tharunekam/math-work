import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.Cross999763Root

private theorem p2 : Nat.Prime 2 := by norm_num1

private theorem p3 : Nat.Prime 3 := by norm_num1

private theorem p13 : Nat.Prime 13 := by norm_num1

private theorem p89 : Nat.Prime 89 := by norm_num1

private theorem p9257 : Nat.Prime 9257 := by
  apply KernelPratt.prime_of_checked 9257 3 [2, 2, 2, 13, 89] (by decide +kernel)
  · exact @KernelPratt.power_one 9257 3 (9257 - 1) [false,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9257) ^ ((9257 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 9257 3 ((9257 - 1) / 2) [false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 9257) ^ ((9257 - 1) / 13) ≠ 1 :=
      @KernelPratt.power_ne_one 9257 3 ((9257 - 1) / 13) [false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 9257) ^ ((9257 - 1) / 89) ≠ 1 :=
      @KernelPratt.power_ne_one 9257 3 ((9257 - 1) / 89) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p2, h2, p2, h2, p13, h13, p89, h89, True.intro⟩

private theorem p166627 : Nat.Prime 166627 := by
  apply KernelPratt.prime_of_checked 166627 2 [2, 3, 3, 9257] (by decide +kernel)
  · exact @KernelPratt.power_one 166627 2 (166627 - 1) [false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 166627) ^ ((166627 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 166627 2 ((166627 - 1) / 2) [true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 166627) ^ ((166627 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 166627 2 ((166627 - 1) / 3) [false,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9257 : (2 : ZMod 166627) ^ ((166627 - 1) / 9257) ≠ 1 :=
      @KernelPratt.power_ne_one 166627 2 ((166627 - 1) / 9257) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p3, h3, p3, h3, p9257, h9257, True.intro⟩

private theorem p999763 : Nat.Prime 999763 := by
  apply KernelPratt.prime_of_checked 999763 3 [2, 3, 166627] (by decide +kernel)
  · exact @KernelPratt.power_one 999763 3 (999763 - 1) [false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 999763) ^ ((999763 - 1) / 2) ≠ 1 :=
      @KernelPratt.power_ne_one 999763 3 ((999763 - 1) / 2) [true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 999763) ^ ((999763 - 1) / 3) ≠ 1 :=
      @KernelPratt.power_ne_one 999763 3 ((999763 - 1) / 3) [false,true,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h166627 : (3 : ZMod 999763) ^ ((999763 - 1) / 166627) ≠ 1 :=
      @KernelPratt.power_ne_one 999763 3 ((999763 - 1) / 166627) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2, h2, p3, h3, p166627, h166627, True.intro⟩

theorem certified : Nat.Prime 999763 := p999763

#print axioms certified

end A154258.Cross999763Root
