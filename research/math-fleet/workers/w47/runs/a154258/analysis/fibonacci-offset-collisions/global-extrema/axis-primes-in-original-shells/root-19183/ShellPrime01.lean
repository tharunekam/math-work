import Mathlib
import KernelPratt
import ShellPrime00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem prime181 : Nat.Prime 181 := by
  apply A154258.KernelPratt.prime_of_checked 181 2 [2,2,3,3,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 181 2 (181-1) [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 181) ^ ((181-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 181 2 ((181-1)/2) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 181) ^ ((181-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 181 2 ((181-1)/3) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 181) ^ ((181-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 181 2 ((181-1)/5) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime197 : Nat.Prime 197 := by
  apply A154258.KernelPratt.prime_of_checked 197 2 [2,2,7,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 197 2 (197-1) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 197) ^ ((197-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 197 2 ((197-1)/2) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 197) ^ ((197-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 197 2 ((197-1)/7) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,True.intro⟩

theorem prime199 : Nat.Prime 199 := by
  apply A154258.KernelPratt.prime_of_checked 199 3 [2,3,3,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 199 3 (199-1) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 199) ^ ((199-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/2) [true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 199) ^ ((199-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/3) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 199) ^ ((199-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/11) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime227 : Nat.Prime 227 := by
  apply A154258.KernelPratt.prime_of_checked 227 2 [2,113] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 227 2 (227-1) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 227) ^ ((227-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227 2 ((227-1)/2) [true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 227) ^ ((227-1)/113) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 227 2 ((227-1)/113) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime113,h113,True.intro⟩

theorem prime229 : Nat.Prime 229 := by
  apply A154258.KernelPratt.prime_of_checked 229 6 [2,2,3,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 229 6 (229-1) [false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 229) ^ ((229-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 229 6 ((229-1)/2) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 229) ^ ((229-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 229 6 ((229-1)/3) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 229) ^ ((229-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 229 6 ((229-1)/19) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime19,h19,True.intro⟩

theorem prime251 : Nat.Prime 251 := by
  apply A154258.KernelPratt.prime_of_checked 251 6 [2,5,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 251 6 (251-1) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 251) ^ ((251-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251 6 ((251-1)/2) [true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 251) ^ ((251-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251 6 ((251-1)/5) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

theorem prime269 : Nat.Prime 269 := by
  apply A154258.KernelPratt.prime_of_checked 269 2 [2,2,67] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 269 2 (269-1) [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 269) ^ ((269-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 269 2 ((269-1)/2) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 269) ^ ((269-1)/67) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 269 2 ((269-1)/67) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime67,h67,True.intro⟩

theorem prime271 : Nat.Prime 271 := by
  apply A154258.KernelPratt.prime_of_checked 271 6 [2,3,3,3,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 271 6 (271-1) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 271) ^ ((271-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/2) [true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 271) ^ ((271-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/3) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 271) ^ ((271-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 271 6 ((271-1)/5) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime283 : Nat.Prime 283 := by
  apply A154258.KernelPratt.prime_of_checked 283 3 [2,3,47] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 283 3 (283-1) [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 283) ^ ((283-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 283 3 ((283-1)/2) [true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 283) ^ ((283-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 283 3 ((283-1)/3) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 283) ^ ((283-1)/47) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 283 3 ((283-1)/47) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime47,h47,True.intro⟩

theorem prime307 : Nat.Prime 307 := by
  apply A154258.KernelPratt.prime_of_checked 307 5 [2,3,3,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 307 5 (307-1) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 307) ^ ((307-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/2) [true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 307) ^ ((307-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/3) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 307) ^ ((307-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 307 5 ((307-1)/17) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

theorem prime311 : Nat.Prime 311 := by
  apply A154258.KernelPratt.prime_of_checked 311 17 [2,5,31] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 311 17 (311-1) [false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 311) ^ ((311-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/2) [true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 311) ^ ((311-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/5) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 311) ^ ((311-1)/31) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 311 17 ((311-1)/31) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime31,h31,True.intro⟩

theorem prime353 : Nat.Prime 353 := by
  apply A154258.KernelPratt.prime_of_checked 353 3 [2,2,2,2,2,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 353 3 (353-1) [false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 353) ^ ((353-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 353 3 ((353-1)/2) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 353) ^ ((353-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 353 3 ((353-1)/11) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,True.intro⟩

theorem prime419 : Nat.Prime 419 := by
  apply A154258.KernelPratt.prime_of_checked 419 2 [2,11,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 419 2 (419-1) [false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 419) ^ ((419-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 419 2 ((419-1)/2) [true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 419) ^ ((419-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 419 2 ((419-1)/11) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 419) ^ ((419-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 419 2 ((419-1)/19) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime19,h19,True.intro⟩

theorem prime797 : Nat.Prime 797 := by
  apply A154258.KernelPratt.prime_of_checked 797 2 [2,2,199] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 797 2 (797-1) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 797) ^ ((797-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 797 2 ((797-1)/2) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 797) ^ ((797-1)/199) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 797 2 ((797-1)/199) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime199,h199,True.intro⟩

theorem prime827 : Nat.Prime 827 := by
  apply A154258.KernelPratt.prime_of_checked 827 2 [2,7,59] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 827 2 (827-1) [false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 827) ^ ((827-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 827 2 ((827-1)/2) [true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 827) ^ ((827-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 827 2 ((827-1)/7) [false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 827) ^ ((827-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 827 2 ((827-1)/59) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime59,h59,True.intro⟩

theorem prime853 : Nat.Prime 853 := by
  apply A154258.KernelPratt.prime_of_checked 853 2 [2,2,3,71] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 853 2 (853-1) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 853) ^ ((853-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/2) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 853) ^ ((853-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/3) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 853) ^ ((853-1)/71) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 853 2 ((853-1)/71) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime71,h71,True.intro⟩

theorem prime857 : Nat.Prime 857 := by
  apply A154258.KernelPratt.prime_of_checked 857 3 [2,2,2,107] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 857 3 (857-1) [false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 857) ^ ((857-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 857 3 ((857-1)/2) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 857) ^ ((857-1)/107) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 857 3 ((857-1)/107) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,True.intro⟩

theorem prime881 : Nat.Prime 881 := by
  apply A154258.KernelPratt.prime_of_checked 881 3 [2,2,2,2,5,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 881 3 (881-1) [false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 881) ^ ((881-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 881 3 ((881-1)/2) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 881) ^ ((881-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 881 3 ((881-1)/5) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 881) ^ ((881-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 881 3 ((881-1)/11) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,True.intro⟩

theorem prime953 : Nat.Prime 953 := by
  apply A154258.KernelPratt.prime_of_checked 953 3 [2,2,2,7,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 953 3 (953-1) [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 953) ^ ((953-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 953 3 ((953-1)/2) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 953) ^ ((953-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 953 3 ((953-1)/7) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 953) ^ ((953-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 953 3 ((953-1)/17) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime17,h17,True.intro⟩

theorem prime1217 : Nat.Prime 1217 := by
  apply A154258.KernelPratt.prime_of_checked 1217 3 [2,2,2,2,2,2,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1217 3 (1217-1) [false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1217) ^ ((1217-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1217 3 ((1217-1)/2) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1217) ^ ((1217-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1217 3 ((1217-1)/19) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime19,h19,True.intro⟩

theorem prime1783 : Nat.Prime 1783 := by
  apply A154258.KernelPratt.prime_of_checked 1783 10 [2,3,3,3,3,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1783 10 (1783-1) [false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1783) ^ ((1783-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1783 10 ((1783-1)/2) [true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1783) ^ ((1783-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1783 10 ((1783-1)/3) [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 1783) ^ ((1783-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1783 10 ((1783-1)/11) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime2129 : Nat.Prime 2129 := by
  apply A154258.KernelPratt.prime_of_checked 2129 3 [2,2,2,2,7,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2129 3 (2129-1) [false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2129) ^ ((2129-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2129 3 ((2129-1)/2) [false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2129) ^ ((2129-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2129 3 ((2129-1)/7) [false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2129) ^ ((2129-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2129 3 ((2129-1)/19) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime19,h19,True.intro⟩

theorem prime2467 : Nat.Prime 2467 := by
  apply A154258.KernelPratt.prime_of_checked 2467 2 [2,3,3,137] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2467 2 (2467-1) [false,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2467) ^ ((2467-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2467 2 ((2467-1)/2) [true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2467) ^ ((2467-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2467 2 ((2467-1)/3) [false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 2467) ^ ((2467-1)/137) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2467 2 ((2467-1)/137) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime137,h137,True.intro⟩

theorem prime2753 : Nat.Prime 2753 := by
  apply A154258.KernelPratt.prime_of_checked 2753 3 [2,2,2,2,2,2,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2753 3 (2753-1) [false,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2753) ^ ((2753-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2753 3 ((2753-1)/2) [false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 2753) ^ ((2753-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2753 3 ((2753-1)/43) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime43,h43,True.intro⟩

theorem prime3109 : Nat.Prime 3109 := by
  apply A154258.KernelPratt.prime_of_checked 3109 6 [2,2,3,7,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3109 6 (3109-1) [false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 3109) ^ ((3109-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3109 6 ((3109-1)/2) [false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3109) ^ ((3109-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3109 6 ((3109-1)/3) [false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 3109) ^ ((3109-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3109 6 ((3109-1)/7) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 3109) ^ ((3109-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3109 6 ((3109-1)/37) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime37,h37,True.intro⟩

theorem prime3301 : Nat.Prime 3301 := by
  apply A154258.KernelPratt.prime_of_checked 3301 6 [2,2,3,5,5,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 3301 6 (3301-1) [false,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 3301) ^ ((3301-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3301 6 ((3301-1)/2) [false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3301) ^ ((3301-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3301 6 ((3301-1)/3) [false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3301) ^ ((3301-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3301 6 ((3301-1)/5) [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 3301) ^ ((3301-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 3301 6 ((3301-1)/11) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime11,h11,True.intro⟩

theorem prime4177 : Nat.Prime 4177 := by
  apply A154258.KernelPratt.prime_of_checked 4177 5 [2,2,2,2,3,3,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 4177 5 (4177-1) [false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4177) ^ ((4177-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4177 5 ((4177-1)/2) [false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4177) ^ ((4177-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4177 5 ((4177-1)/3) [false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 4177) ^ ((4177-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4177 5 ((4177-1)/29) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime4259 : Nat.Prime 4259 := by
  apply A154258.KernelPratt.prime_of_checked 4259 2 [2,2129] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 4259 2 (4259-1) [false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4259) ^ ((4259-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4259 2 ((4259-1)/2) [true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2129 : (2 : ZMod 4259) ^ ((4259-1)/2129) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 4259 2 ((4259-1)/2129) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2129,h2129,True.intro⟩

theorem prime5573 : Nat.Prime 5573 := by
  apply A154258.KernelPratt.prime_of_checked 5573 2 [2,2,7,199] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5573 2 (5573-1) [false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5573) ^ ((5573-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5573 2 ((5573-1)/2) [false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 5573) ^ ((5573-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5573 2 ((5573-1)/7) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 5573) ^ ((5573-1)/199) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5573 2 ((5573-1)/199) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime199,h199,True.intro⟩

theorem prime8627 : Nat.Prime 8627 := by
  apply A154258.KernelPratt.prime_of_checked 8627 2 [2,19,227] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8627 2 (8627-1) [false,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8627) ^ ((8627-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8627 2 ((8627-1)/2) [true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 8627) ^ ((8627-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8627 2 ((8627-1)/19) [false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 8627) ^ ((8627-1)/227) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8627 2 ((8627-1)/227) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime227,h227,True.intro⟩

end A154258.TwelvePrimes
