import Mathlib
import SharpPrime00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p103 : Nat.Prime 103 := by
  apply A154258.KernelPratt.prime_of_checked 103 5 [2,3,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 103 5 (103-1) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 103) ^ ((103-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/2) [true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 103) ^ ((103-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/3) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 103) ^ ((103-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 103 5 ((103-1)/17) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p17,h17,True.intro⟩

theorem p107 : Nat.Prime 107 := by
  apply A154258.KernelPratt.prime_of_checked 107 2 [2,53] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 107 2 (107-1) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107) ^ ((107-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107 2 ((107-1)/2) [true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 107) ^ ((107-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107 2 ((107-1)/53) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p53,h53,True.intro⟩

theorem p113 : Nat.Prime 113 := by
  apply A154258.KernelPratt.prime_of_checked 113 3 [2,2,2,2,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 113 3 (113-1) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 113) ^ ((113-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 113 3 ((113-1)/2) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 113) ^ ((113-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 113 3 ((113-1)/7) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p7,h7,True.intro⟩

theorem p127 : Nat.Prime 127 := by
  apply A154258.KernelPratt.prime_of_checked 127 3 [2,3,3,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 127 3 (127-1) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 127) ^ ((127-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 127 3 ((127-1)/2) [true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 127) ^ ((127-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 127 3 ((127-1)/3) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 127) ^ ((127-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 127 3 ((127-1)/7) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p7,h7,True.intro⟩

theorem p131 : Nat.Prime 131 := by
  apply A154258.KernelPratt.prime_of_checked 131 2 [2,5,13] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 131 2 (131-1) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 131) ^ ((131-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 131 2 ((131-1)/2) [true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 131) ^ ((131-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 131 2 ((131-1)/5) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 131) ^ ((131-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 131 2 ((131-1)/13) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p13,h13,True.intro⟩

theorem p149 : Nat.Prime 149 := by
  apply A154258.KernelPratt.prime_of_checked 149 2 [2,2,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 149 2 (149-1) [false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 149) ^ ((149-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 149 2 ((149-1)/2) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 149) ^ ((149-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 149 2 ((149-1)/37) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p37,h37,True.intro⟩

theorem p151 : Nat.Prime 151 := by
  apply A154258.KernelPratt.prime_of_checked 151 6 [2,3,5,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 151 6 (151-1) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 151) ^ ((151-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 151 6 ((151-1)/2) [true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 151) ^ ((151-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 151 6 ((151-1)/3) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 151) ^ ((151-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 151 6 ((151-1)/5) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p5,h5,p5,h5,True.intro⟩

theorem p167 : Nat.Prime 167 := by
  apply A154258.KernelPratt.prime_of_checked 167 5 [2,83] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 167 5 (167-1) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 167) ^ ((167-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 167 5 ((167-1)/2) [true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 167) ^ ((167-1)/83) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 167 5 ((167-1)/83) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p83,h83,True.intro⟩

theorem p173 : Nat.Prime 173 := by
  apply A154258.KernelPratt.prime_of_checked 173 2 [2,2,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 173 2 (173-1) [false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 173) ^ ((173-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 173 2 ((173-1)/2) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 173) ^ ((173-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 173 2 ((173-1)/43) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p43,h43,True.intro⟩

theorem p179 : Nat.Prime 179 := by
  apply A154258.KernelPratt.prime_of_checked 179 2 [2,89] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 179 2 (179-1) [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 179) ^ ((179-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 179 2 ((179-1)/2) [true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 179) ^ ((179-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 179 2 ((179-1)/89) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p89,h89,True.intro⟩

theorem p191 : Nat.Prime 191 := by
  apply A154258.KernelPratt.prime_of_checked 191 19 [2,5,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 191 19 (191-1) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 191) ^ ((191-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 191 19 ((191-1)/2) [true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 191) ^ ((191-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 191 19 ((191-1)/5) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (19 : ZMod 191) ^ ((191-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 191 19 ((191-1)/19) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p19,h19,True.intro⟩

theorem p193 : Nat.Prime 193 := by
  apply A154258.KernelPratt.prime_of_checked 193 5 [2,2,2,2,2,2,3] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 193 5 (193-1) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 193) ^ ((193-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193 5 ((193-1)/2) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 193) ^ ((193-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 193 5 ((193-1)/3) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,True.intro⟩

theorem p197 : Nat.Prime 197 := by
  apply A154258.KernelPratt.prime_of_checked 197 2 [2,2,7,7] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 197 2 (197-1) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 197) ^ ((197-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 197 2 ((197-1)/2) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 197) ^ ((197-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 197 2 ((197-1)/7) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p7,h7,p7,h7,True.intro⟩

theorem p199 : Nat.Prime 199 := by
  apply A154258.KernelPratt.prime_of_checked 199 3 [2,3,3,11] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 199 3 (199-1) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 199) ^ ((199-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/2) [true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 199) ^ ((199-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/3) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 199) ^ ((199-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 199 3 ((199-1)/11) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p11,h11,True.intro⟩

theorem p223 : Nat.Prime 223 := by
  apply A154258.KernelPratt.prime_of_checked 223 3 [2,3,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 223 3 (223-1) [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 223) ^ ((223-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 223 3 ((223-1)/2) [true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 223) ^ ((223-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 223 3 ((223-1)/3) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 223) ^ ((223-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 223 3 ((223-1)/37) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p37,h37,True.intro⟩

end A154258.SharpPrimes
