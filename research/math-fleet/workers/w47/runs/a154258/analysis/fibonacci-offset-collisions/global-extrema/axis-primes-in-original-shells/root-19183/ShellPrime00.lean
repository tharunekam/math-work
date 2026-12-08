import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem prime2 : Nat.Prime 2 := by norm_num1

theorem prime3 : Nat.Prime 3 := by norm_num1

theorem prime5 : Nat.Prime 5 := by norm_num1

theorem prime7 : Nat.Prime 7 := by norm_num1

theorem prime11 : Nat.Prime 11 := by norm_num1

theorem prime13 : Nat.Prime 13 := by norm_num1

theorem prime17 : Nat.Prime 17 := by norm_num1

theorem prime19 : Nat.Prime 19 := by norm_num1

theorem prime23 : Nat.Prime 23 := by norm_num1

theorem prime29 : Nat.Prime 29 := by norm_num1

theorem prime31 : Nat.Prime 31 := by norm_num1

theorem prime37 : Nat.Prime 37 := by norm_num1

theorem prime43 : Nat.Prime 43 := by norm_num1

theorem prime47 : Nat.Prime 47 := by norm_num1

theorem prime53 : Nat.Prime 53 := by norm_num1

theorem prime59 : Nat.Prime 59 := by norm_num1

theorem prime61 : Nat.Prime 61 := by norm_num1

theorem prime67 : Nat.Prime 67 := by norm_num1

theorem prime71 : Nat.Prime 71 := by norm_num1

theorem prime73 : Nat.Prime 73 := by norm_num1

theorem prime79 : Nat.Prime 79 := by norm_num1

theorem prime89 : Nat.Prime 89 := by norm_num1

theorem prime97 : Nat.Prime 97 := by norm_num1

theorem prime101 : Nat.Prime 101 := by
  apply A154258.KernelPratt.prime_of_checked 101 2 [2,2,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 101 2 (101-1) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 101) ^ ((101-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 101 2 ((101-1)/2) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 101) ^ ((101-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 101 2 ((101-1)/5) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,True.intro⟩

theorem prime103 : Nat.Prime 103 := by
  apply A154258.KernelPratt.prime_of_checked 103 5 [2,3,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 103 5 (103-1) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 103) ^ ((103-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/2) [true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 103) ^ ((103-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/3) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 103) ^ ((103-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/17) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,True.intro⟩

theorem prime107 : Nat.Prime 107 := by
  apply A154258.KernelPratt.prime_of_checked 107 2 [2,53] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 107 2 (107-1) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107) ^ ((107-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107 2 ((107-1)/2) [true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 107) ^ ((107-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107 2 ((107-1)/53) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime53,h53,True.intro⟩

theorem prime109 : Nat.Prime 109 := by
  apply A154258.KernelPratt.prime_of_checked 109 6 [2,2,3,3,3] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 109 6 (109-1) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 109) ^ ((109-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 109 6 ((109-1)/2) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 109) ^ ((109-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 109 6 ((109-1)/3) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime113 : Nat.Prime 113 := by
  apply A154258.KernelPratt.prime_of_checked 113 3 [2,2,2,2,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 113 3 (113-1) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 113) ^ ((113-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 113 3 ((113-1)/2) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 113) ^ ((113-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 113 3 ((113-1)/7) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,True.intro⟩

theorem prime137 : Nat.Prime 137 := by
  apply A154258.KernelPratt.prime_of_checked 137 3 [2,2,2,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 137 3 (137-1) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 137) ^ ((137-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 137 3 ((137-1)/2) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 137) ^ ((137-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 137 3 ((137-1)/17) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,True.intro⟩

theorem prime139 : Nat.Prime 139 := by
  apply A154258.KernelPratt.prime_of_checked 139 2 [2,3,23] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 139 2 (139-1) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 139) ^ ((139-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 139 2 ((139-1)/2) [true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 139) ^ ((139-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 139 2 ((139-1)/3) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 139) ^ ((139-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 139 2 ((139-1)/23) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,True.intro⟩

end A154258.TwelvePrimes
