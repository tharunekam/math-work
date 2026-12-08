import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p2 : Nat.Prime 2 := by norm_num1

theorem p3 : Nat.Prime 3 := by norm_num1

theorem p5 : Nat.Prime 5 := by norm_num1

theorem p7 : Nat.Prime 7 := by norm_num1

theorem p11 : Nat.Prime 11 := by norm_num1

theorem p13 : Nat.Prime 13 := by norm_num1

theorem p17 : Nat.Prime 17 := by norm_num1

theorem p19 : Nat.Prime 19 := by norm_num1

theorem p23 : Nat.Prime 23 := by norm_num1

theorem p29 : Nat.Prime 29 := by norm_num1

theorem p31 : Nat.Prime 31 := by norm_num1

theorem p37 : Nat.Prime 37 := by norm_num1

theorem p41 : Nat.Prime 41 := by norm_num1

theorem p43 : Nat.Prime 43 := by norm_num1

theorem p47 : Nat.Prime 47 := by norm_num1

theorem p53 : Nat.Prime 53 := by norm_num1

theorem p59 : Nat.Prime 59 := by norm_num1

theorem p61 : Nat.Prime 61 := by norm_num1

theorem p67 : Nat.Prime 67 := by norm_num1

theorem p71 : Nat.Prime 71 := by norm_num1

theorem p73 : Nat.Prime 73 := by norm_num1

theorem p79 : Nat.Prime 79 := by norm_num1

theorem p83 : Nat.Prime 83 := by norm_num1

theorem p89 : Nat.Prime 89 := by norm_num1

theorem p97 : Nat.Prime 97 := by norm_num1

theorem p101 : Nat.Prime 101 := by
  apply A154258.KernelPratt.prime_of_checked 101 2 [2,2,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 101 2 (101-1) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 101) ^ ((101-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 101 2 ((101-1)/2) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 101) ^ ((101-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 101 2 ((101-1)/5) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p5,h5,True.intro⟩

end A154258.SharpPrimes
