import Mathlib
import KernelPratt
import ShellPrime02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem prime12266249 : Nat.Prime 12266249 := by
  apply A154258.KernelPratt.prime_of_checked 12266249 3 [2,2,2,17,19,47,101] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12266249 3 (12266249-1) [false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12266249) ^ ((12266249-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12266249 3 ((12266249-1)/2) [false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 12266249) ^ ((12266249-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12266249 3 ((12266249-1)/17) [false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 12266249) ^ ((12266249-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12266249 3 ((12266249-1)/19) [false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 12266249) ^ ((12266249-1)/47) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12266249 3 ((12266249-1)/47) [false,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 12266249) ^ ((12266249-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12266249 3 ((12266249-1)/101) [false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime19,h19,prime47,h47,prime101,h101,True.intro⟩

theorem prime15332687 : Nat.Prime 15332687 := by
  apply A154258.KernelPratt.prime_of_checked 15332687 5 [2,797,9619] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 15332687 5 (15332687-1) [false,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15332687) ^ ((15332687-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332687 5 ((15332687-1)/2) [true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h797 : (5 : ZMod 15332687) ^ ((15332687-1)/797) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332687 5 ((15332687-1)/797) [false,true,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9619 : (5 : ZMod 15332687) ^ ((15332687-1)/9619) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332687 5 ((15332687-1)/9619) [false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime797,h797,prime9619,h9619,True.intro⟩

theorem prime15332813 : Nat.Prime 15332813 := by
  apply A154258.KernelPratt.prime_of_checked 15332813 2 [2,2,11,23,109,139] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 15332813 2 (15332813-1) [false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15332813) ^ ((15332813-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332813 2 ((15332813-1)/2) [false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 15332813) ^ ((15332813-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332813 2 ((15332813-1)/11) [false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 15332813) ^ ((15332813-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332813 2 ((15332813-1)/23) [false,false,true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 15332813) ^ ((15332813-1)/109) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332813 2 ((15332813-1)/109) [false,false,true,true,true,true,true,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 15332813) ^ ((15332813-1)/139) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 15332813 2 ((15332813-1)/139) [false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime23,h23,prime109,h109,prime139,h139,True.intro⟩

theorem prime36798787 : Nat.Prime 36798787 := by
  apply A154258.KernelPratt.prime_of_checked 36798787 2 [2,3,3,3,3,227153] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 36798787 2 (36798787-1) [false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 36798787) ^ ((36798787-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 36798787 2 ((36798787-1)/2) [true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 36798787) ^ ((36798787-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 36798787 2 ((36798787-1)/3) [false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h227153 : (2 : ZMod 36798787) ^ ((36798787-1)/227153) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 36798787 2 ((36798787-1)/227153) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime227153,h227153,True.intro⟩

theorem prime45983291 : Nat.Prime 45983291 := by
  apply A154258.KernelPratt.prime_of_checked 45983291 2 [2,5,4598329] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 45983291 2 (45983291-1) [false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45983291) ^ ((45983291-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45983291 2 ((45983291-1)/2) [true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 45983291) ^ ((45983291-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45983291 2 ((45983291-1)/5) [false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4598329 : (2 : ZMod 45983291) ^ ((45983291-1)/4598329) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45983291 2 ((45983291-1)/4598329) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime4598329,h4598329,True.intro⟩

theorem prime52129829 : Nat.Prime 52129829 := by
  apply A154258.KernelPratt.prime_of_checked 52129829 2 [2,2,307,42451] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 52129829 2 (52129829-1) [false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 52129829) ^ ((52129829-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52129829 2 ((52129829-1)/2) [false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 52129829) ^ ((52129829-1)/307) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52129829 2 ((52129829-1)/307) [false,false,true,true,false,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h42451 : (2 : ZMod 52129829) ^ ((52129829-1)/42451) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52129829 2 ((52129829-1)/42451) [false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime307,h307,prime42451,h42451,True.intro⟩

theorem prime52137581 : Nat.Prime 52137581 := by
  apply A154258.KernelPratt.prime_of_checked 52137581 7 [2,2,5,11,269,881] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 52137581 7 (52137581-1) [false,false,true,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 52137581) ^ ((52137581-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52137581 7 ((52137581-1)/2) [false,true,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 52137581) ^ ((52137581-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52137581 7 ((52137581-1)/5) [false,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 52137581) ^ ((52137581-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52137581 7 ((52137581-1)/11) [false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (7 : ZMod 52137581) ^ ((52137581-1)/269) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52137581 7 ((52137581-1)/269) [false,false,true,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h881 : (7 : ZMod 52137581) ^ ((52137581-1)/881) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52137581 7 ((52137581-1)/881) [false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime269,h269,prime881,h881,True.intro⟩

theorem prime54282337 : Nat.Prime 54282337 := by
  apply A154258.KernelPratt.prime_of_checked 54282337 10 [2,2,2,2,2,3,565441] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 54282337 10 (54282337-1) [false,false,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 54282337) ^ ((54282337-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 54282337 10 ((54282337-1)/2) [false,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 54282337) ^ ((54282337-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 54282337 10 ((54282337-1)/3) [false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h565441 : (10 : ZMod 54282337) ^ ((54282337-1)/565441) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 54282337 10 ((54282337-1)/565441) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime565441,h565441,True.intro⟩

theorem prime100073201 : Nat.Prime 100073201 := by
  apply A154258.KernelPratt.prime_of_checked 100073201 3 [2,2,2,2,5,5,29,8627] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 100073201 3 (100073201-1) [false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100073201) ^ ((100073201-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 100073201 3 ((100073201-1)/2) [false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100073201) ^ ((100073201-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 100073201 3 ((100073201-1)/5) [false,false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 100073201) ^ ((100073201-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 100073201 3 ((100073201-1)/29) [false,false,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8627 : (3 : ZMod 100073201) ^ ((100073201-1)/8627) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 100073201 3 ((100073201-1)/8627) [false,false,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime29,h29,prime8627,h8627,True.intro⟩

theorem prime202411529 : Nat.Prime 202411529 := by
  apply A154258.KernelPratt.prime_of_checked 202411529 3 [2,2,2,11,2300131] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 202411529 3 (202411529-1) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 202411529) ^ ((202411529-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 202411529 3 ((202411529-1)/2) [false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 202411529) ^ ((202411529-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 202411529 3 ((202411529-1)/11) [false,false,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2300131 : (3 : ZMod 202411529) ^ ((202411529-1)/2300131) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 202411529 3 ((202411529-1)/2300131) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime2300131,h2300131,True.intro⟩

theorem prime248172637 : Nat.Prime 248172637 := by
  apply A154258.KernelPratt.prime_of_checked 248172637 5 [2,2,3,953,21701] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 248172637 5 (248172637-1) [false,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 248172637) ^ ((248172637-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248172637 5 ((248172637-1)/2) [false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 248172637) ^ ((248172637-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248172637 5 ((248172637-1)/3) [false,false,true,false,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h953 : (5 : ZMod 248172637) ^ ((248172637-1)/953) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248172637 5 ((248172637-1)/953) [false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21701 : (5 : ZMod 248172637) ^ ((248172637-1)/21701) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248172637 5 ((248172637-1)/21701) [false,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime953,h953,prime21701,h21701,True.intro⟩

theorem prime248175619 : Nat.Prime 248175619 := by
  apply A154258.KernelPratt.prime_of_checked 248175619 2 [2,3,43,73,13177] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 248175619 2 (248175619-1) [false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 248175619) ^ ((248175619-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248175619 2 ((248175619-1)/2) [true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 248175619) ^ ((248175619-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248175619 2 ((248175619-1)/3) [false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 248175619) ^ ((248175619-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248175619 2 ((248175619-1)/43) [false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 248175619) ^ ((248175619-1)/73) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248175619 2 ((248175619-1)/73) [false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13177 : (2 : ZMod 248175619) ^ ((248175619-1)/13177) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 248175619 2 ((248175619-1)/13177) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime43,h43,prime73,h73,prime13177,h13177,True.intro⟩

theorem prime265654321 : Nat.Prime 265654321 := by
  apply A154258.KernelPratt.prime_of_checked 265654321 43 [2,2,2,2,3,5,89,12437] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 265654321 43 (265654321-1) [false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (43 : ZMod 265654321) ^ ((265654321-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265654321 43 ((265654321-1)/2) [false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (43 : ZMod 265654321) ^ ((265654321-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265654321 43 ((265654321-1)/3) [false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (43 : ZMod 265654321) ^ ((265654321-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265654321 43 ((265654321-1)/5) [false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (43 : ZMod 265654321) ^ ((265654321-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265654321 43 ((265654321-1)/89) [false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12437 : (43 : ZMod 265654321) ^ ((265654321-1)/12437) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265654321 43 ((265654321-1)/12437) [false,false,false,false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime89,h89,prime12437,h12437,True.intro⟩

theorem prime265681991 : Nat.Prime 265681991 := by
  apply A154258.KernelPratt.prime_of_checked 265681991 14 [2,5,7,3795457] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 265681991 14 (265681991-1) [false,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 265681991) ^ ((265681991-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265681991 14 ((265681991-1)/2) [true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 265681991) ^ ((265681991-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265681991 14 ((265681991-1)/5) [false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 265681991) ^ ((265681991-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265681991 14 ((265681991-1)/7) [false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3795457 : (14 : ZMod 265681991) ^ ((265681991-1)/3795457) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 265681991 14 ((265681991-1)/3795457) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime3795457,h3795457,True.intro⟩

theorem prime328899409 : Nat.Prime 328899409 := by
  apply A154258.KernelPratt.prime_of_checked 328899409 13 [2,2,2,2,3,17,403063] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 328899409 13 (328899409-1) [false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 328899409) ^ ((328899409-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 328899409 13 ((328899409-1)/2) [false,false,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 328899409) ^ ((328899409-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 328899409 13 ((328899409-1)/3) [false,false,false,false,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 328899409) ^ ((328899409-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 328899409 13 ((328899409-1)/17) [false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h403063 : (13 : ZMod 328899409) ^ ((328899409-1)/403063) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 328899409 13 ((328899409-1)/403063) [false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime403063,h403063,True.intro⟩

theorem prime361310437 : Nat.Prime 361310437 := by
  apply A154258.KernelPratt.prime_of_checked 361310437 2 [2,2,3,3,3,3345467] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 361310437 2 (361310437-1) [false,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 361310437) ^ ((361310437-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 361310437 2 ((361310437-1)/2) [false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 361310437) ^ ((361310437-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 361310437 2 ((361310437-1)/3) [false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3345467 : (2 : ZMod 361310437) ^ ((361310437-1)/3345467) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 361310437 2 ((361310437-1)/3345467) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3345467,h3345467,True.intro⟩

theorem prime365438131 : Nat.Prime 365438131 := by
  apply A154258.KernelPratt.prime_of_checked 365438131 2 [2,3,5,12181271] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 365438131 2 (365438131-1) [false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 365438131) ^ ((365438131-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 365438131 2 ((365438131-1)/2) [true,false,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 365438131) ^ ((365438131-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 365438131 2 ((365438131-1)/3) [false,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 365438131) ^ ((365438131-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 365438131 2 ((365438131-1)/5) [false,true,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12181271 : (2 : ZMod 365438131) ^ ((365438131-1)/12181271) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 365438131 2 ((365438131-1)/12181271) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime12181271,h12181271,True.intro⟩

theorem prime367866329 : Nat.Prime 367866329 := by
  apply A154258.KernelPratt.prime_of_checked 367866329 3 [2,2,2,45983291] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367866329 3 (367866329-1) [false,false,false,true,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367866329) ^ ((367866329-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367866329 3 ((367866329-1)/2) [false,false,true,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45983291 : (3 : ZMod 367866329) ^ ((367866329-1)/45983291) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367866329 3 ((367866329-1)/45983291) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime45983291,h45983291,True.intro⟩

theorem prime367929461 : Nat.Prime 367929461 := by
  apply A154258.KernelPratt.prime_of_checked 367929461 2 [2,2,5,3301,5573] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367929461 2 (367929461-1) [false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367929461) ^ ((367929461-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367929461 2 ((367929461-1)/2) [false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 367929461) ^ ((367929461-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367929461 2 ((367929461-1)/5) [false,false,true,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3301 : (2 : ZMod 367929461) ^ ((367929461-1)/3301) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367929461 2 ((367929461-1)/3301) [false,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5573 : (2 : ZMod 367929461) ^ ((367929461-1)/5573) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367929461 2 ((367929461-1)/5573) [false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime3301,h3301,prime5573,h5573,True.intro⟩

theorem prime367976993 : Nat.Prime 367976993 := by
  apply A154258.KernelPratt.prime_of_checked 367976993 3 [2,2,2,2,2,2753,4177] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367976993 3 (367976993-1) [false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367976993) ^ ((367976993-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367976993 3 ((367976993-1)/2) [false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2753 : (3 : ZMod 367976993) ^ ((367976993-1)/2753) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367976993 3 ((367976993-1)/2753) [false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4177 : (3 : ZMod 367976993) ^ ((367976993-1)/4177) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367976993 3 ((367976993-1)/4177) [false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2753,h2753,prime4177,h4177,True.intro⟩

theorem prime367984489 : Nat.Prime 367984489 := by
  apply A154258.KernelPratt.prime_of_checked 367984489 7 [2,2,2,3,15332687] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367984489 7 (367984489-1) [false,false,false,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 367984489) ^ ((367984489-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367984489 7 ((367984489-1)/2) [false,false,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 367984489) ^ ((367984489-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367984489 7 ((367984489-1)/3) [false,false,false,true,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15332687 : (7 : ZMod 367984489) ^ ((367984489-1)/15332687) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367984489 7 ((367984489-1)/15332687) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime15332687,h15332687,True.intro⟩

theorem prime367986557 : Nat.Prime 367986557 := by
  apply A154258.KernelPratt.prime_of_checked 367986557 2 [2,2,7,17,773081] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367986557 2 (367986557-1) [false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367986557) ^ ((367986557-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986557 2 ((367986557-1)/2) [false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 367986557) ^ ((367986557-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986557 2 ((367986557-1)/7) [false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 367986557) ^ ((367986557-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986557 2 ((367986557-1)/17) [false,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h773081 : (2 : ZMod 367986557) ^ ((367986557-1)/773081) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986557 2 ((367986557-1)/773081) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime17,h17,prime773081,h773081,True.intro⟩

theorem prime367986701 : Nat.Prime 367986701 := by
  apply A154258.KernelPratt.prime_of_checked 367986701 3 [2,2,5,5,3679867] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367986701 3 (367986701-1) [false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367986701) ^ ((367986701-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986701 3 ((367986701-1)/2) [false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 367986701) ^ ((367986701-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986701 3 ((367986701-1)/5) [false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3679867 : (3 : ZMod 367986701) ^ ((367986701-1)/3679867) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367986701 3 ((367986701-1)/3679867) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime3679867,h3679867,True.intro⟩

theorem prime367987091 : Nat.Prime 367987091 := by
  apply A154258.KernelPratt.prime_of_checked 367987091 2 [2,5,29,1268921] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987091 2 (367987091-1) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367987091) ^ ((367987091-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987091 2 ((367987091-1)/2) [true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 367987091) ^ ((367987091-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987091 2 ((367987091-1)/5) [false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 367987091) ^ ((367987091-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987091 2 ((367987091-1)/29) [false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1268921 : (2 : ZMod 367987091) ^ ((367987091-1)/1268921) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987091 2 ((367987091-1)/1268921) [false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime29,h29,prime1268921,h1268921,True.intro⟩

theorem prime367987471 : Nat.Prime 367987471 := by
  apply A154258.KernelPratt.prime_of_checked 367987471 3 [2,3,5,12266249] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987471 3 (367987471-1) [false,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367987471) ^ ((367987471-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987471 3 ((367987471-1)/2) [true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 367987471) ^ ((367987471-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987471 3 ((367987471-1)/3) [false,true,false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 367987471) ^ ((367987471-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987471 3 ((367987471-1)/5) [false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12266249 : (3 : ZMod 367987471) ^ ((367987471-1)/12266249) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987471 3 ((367987471-1)/12266249) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime12266249,h12266249,True.intro⟩

theorem prime367987481 : Nat.Prime 367987481 := by
  apply A154258.KernelPratt.prime_of_checked 367987481 3 [2,2,2,5,7,53,137,181] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987481 3 (367987481-1) [false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 367987481) ^ ((367987481-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/2) [false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 367987481) ^ ((367987481-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/5) [false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 367987481) ^ ((367987481-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/7) [false,false,false,true,false,true,false,false,false,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 367987481) ^ ((367987481-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/53) [false,false,false,true,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 367987481) ^ ((367987481-1)/137) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/137) [false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 367987481) ^ ((367987481-1)/181) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987481 3 ((367987481-1)/181) [false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime53,h53,prime137,h137,prime181,h181,True.intro⟩

theorem prime367987483 : Nat.Prime 367987483 := by
  apply A154258.KernelPratt.prime_of_checked 367987483 2 [2,3,3,3,103,66161] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987483 2 (367987483-1) [false,true,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367987483) ^ ((367987483-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987483 2 ((367987483-1)/2) [true,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 367987483) ^ ((367987483-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987483 2 ((367987483-1)/3) [false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 367987483) ^ ((367987483-1)/103) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987483 2 ((367987483-1)/103) [false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h66161 : (2 : ZMod 367987483) ^ ((367987483-1)/66161) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987483 2 ((367987483-1)/66161) [false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime103,h103,prime66161,h66161,True.intro⟩

theorem prime367987513 : Nat.Prime 367987513 := by
  apply A154258.KernelPratt.prime_of_checked 367987513 5 [2,2,2,3,15332813] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987513 5 (367987513-1) [false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 367987513) ^ ((367987513-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987513 5 ((367987513-1)/2) [false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 367987513) ^ ((367987513-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987513 5 ((367987513-1)/3) [false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15332813 : (5 : ZMod 367987513) ^ ((367987513-1)/15332813) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987513 5 ((367987513-1)/15332813) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime15332813,h15332813,True.intro⟩

theorem prime367987589 : Nat.Prime 367987589 := by
  apply A154258.KernelPratt.prime_of_checked 367987589 2 [2,2,89,419,2467] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987589 2 (367987589-1) [false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 367987589) ^ ((367987589-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987589 2 ((367987589-1)/2) [false,true,false,false,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 367987589) ^ ((367987589-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987589 2 ((367987589-1)/89) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (2 : ZMod 367987589) ^ ((367987589-1)/419) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987589 2 ((367987589-1)/419) [false,false,true,true,false,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2467 : (2 : ZMod 367987589) ^ ((367987589-1)/2467) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987589 2 ((367987589-1)/2467) [false,false,true,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime89,h89,prime419,h419,prime2467,h2467,True.intro⟩

theorem prime367987871 : Nat.Prime 367987871 := by
  apply A154258.KernelPratt.prime_of_checked 367987871 11 [2,5,36798787] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 367987871 11 (367987871-1) [false,true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 367987871) ^ ((367987871-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987871 11 ((367987871-1)/2) [true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 367987871) ^ ((367987871-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987871 11 ((367987871-1)/5) [false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36798787 : (11 : ZMod 367987871) ^ ((367987871-1)/36798787) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 367987871 11 ((367987871-1)/36798787) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime36798787,h36798787,True.intro⟩

end A154258.TwelvePrimes
