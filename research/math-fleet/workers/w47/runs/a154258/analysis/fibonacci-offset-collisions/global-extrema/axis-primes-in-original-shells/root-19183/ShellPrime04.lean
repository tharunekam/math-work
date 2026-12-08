import Mathlib
import KernelPratt
import ShellPrime03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem prime367988581 : Nat.Prime 367988581 := by
  apply A154258.KernelPratt.prime_of_checked 367988581 2 [2,2,3,3,5,19,107599] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367988581 2 (367988581-1) [false,false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367988581) ^ ((367988581-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367988581 2 ((367988581-1)/2) [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 367988581) ^ ((367988581-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367988581 2 ((367988581-1)/3) [false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 367988581) ^ ((367988581-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367988581 2 ((367988581-1)/5) [false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 367988581) ^ ((367988581-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367988581 2 ((367988581-1)/19) [false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107599 : (2 : ZMod 367988581) ^ ((367988581-1)/107599) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367988581 2 ((367988581-1)/107599) [false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,prime107599,h107599,True.intro⟩

theorem prime367990039 : Nat.Prime 367990039 := by
  apply A154258.KernelPratt.prime_of_checked 367990039 3 [2,3,3,13,1572607] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367990039 3 (367990039-1) [false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367990039) ^ ((367990039-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367990039 3 ((367990039-1)/2) [true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 367990039) ^ ((367990039-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367990039 3 ((367990039-1)/3) [false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 367990039) ^ ((367990039-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367990039 3 ((367990039-1)/13) [false,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1572607 : (3 : ZMod 367990039) ^ ((367990039-1)/1572607) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367990039 3 ((367990039-1)/1572607) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime1572607,h1572607,True.intro⟩

theorem prime367993877 : Nat.Prime 367993877 := by
  apply A154258.KernelPratt.prime_of_checked 367993877 2 [2,2,29,73,43457] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367993877 2 (367993877-1) [false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367993877) ^ ((367993877-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367993877 2 ((367993877-1)/2) [false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 367993877) ^ ((367993877-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367993877 2 ((367993877-1)/29) [false,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 367993877) ^ ((367993877-1)/73) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367993877 2 ((367993877-1)/73) [false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43457 : (2 : ZMod 367993877) ^ ((367993877-1)/43457) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367993877 2 ((367993877-1)/43457) [false,false,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime29,h29,prime73,h73,prime43457,h43457,True.intro⟩

theorem prime367995317 : Nat.Prime 367995317 := by
  apply A154258.KernelPratt.prime_of_checked 367995317 2 [2,2,13,7076833] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367995317 2 (367995317-1) [false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367995317) ^ ((367995317-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995317 2 ((367995317-1)/2) [false,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 367995317) ^ ((367995317-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995317 2 ((367995317-1)/13) [false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7076833 : (2 : ZMod 367995317) ^ ((367995317-1)/7076833) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995317 2 ((367995317-1)/7076833) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime7076833,h7076833,True.intro⟩

theorem prime367995851 : Nat.Prime 367995851 := by
  apply A154258.KernelPratt.prime_of_checked 367995851 6 [2,5,5,7359917] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367995851 6 (367995851-1) [false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 367995851) ^ ((367995851-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995851 6 ((367995851-1)/2) [true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 367995851) ^ ((367995851-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995851 6 ((367995851-1)/5) [false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7359917 : (6 : ZMod 367995851) ^ ((367995851-1)/7359917) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367995851 6 ((367995851-1)/7359917) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7359917,h7359917,True.intro⟩

theorem prime368001019 : Nat.Prime 368001019 := by
  apply A154258.KernelPratt.prime_of_checked 368001019 2 [2,3,3,7,11,265513] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 368001019 2 (368001019-1) [false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 368001019) ^ ((368001019-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 368001019 2 ((368001019-1)/2) [true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 368001019) ^ ((368001019-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 368001019 2 ((368001019-1)/3) [false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 368001019) ^ ((368001019-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 368001019 2 ((368001019-1)/7) [false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 368001019) ^ ((368001019-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 368001019 2 ((368001019-1)/11) [false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h265513 : (2 : ZMod 368001019) ^ ((368001019-1)/265513) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 368001019 2 ((368001019-1)/265513) [false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime11,h11,prime265513,h265513,True.intro⟩

end A154258.TwelvePrimes
