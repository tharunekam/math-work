import Mathlib
import SharpPrime11

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p1662701 : Nat.Prime 1662701 := by
  apply A154258.KernelPratt.prime_of_checked 1662701 2 [2,2,5,5,13,1279] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1662701 2 (1662701-1) [false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1662701) ^ ((1662701-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1662701 2 ((1662701-1)/2) [false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1662701) ^ ((1662701-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1662701 2 ((1662701-1)/5) [false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1662701) ^ ((1662701-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1662701 2 ((1662701-1)/13) [false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1279 : (2 : ZMod 1662701) ^ ((1662701-1)/1279) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1662701 2 ((1662701-1)/1279) [false,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p5,h5,p13,h13,p1279,h1279,True.intro⟩

theorem p1762451 : Nat.Prime 1762451 := by
  apply A154258.KernelPratt.prime_of_checked 1762451 2 [2,5,5,101,349] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1762451 2 (1762451-1) [false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1762451) ^ ((1762451-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1762451 2 ((1762451-1)/2) [true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1762451) ^ ((1762451-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1762451 2 ((1762451-1)/5) [false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 1762451) ^ ((1762451-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1762451 2 ((1762451-1)/101) [false,true,false,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h349 : (2 : ZMod 1762451) ^ ((1762451-1)/349) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1762451 2 ((1762451-1)/349) [false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p5,h5,p101,h101,p349,h349,True.intro⟩

theorem p1964797 : Nat.Prime 1964797 := by
  apply A154258.KernelPratt.prime_of_checked 1964797 6 [2,2,3,163733] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 1964797 6 (1964797-1) [false,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1964797) ^ ((1964797-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1964797 6 ((1964797-1)/2) [false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1964797) ^ ((1964797-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1964797 6 ((1964797-1)/3) [false,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163733 : (6 : ZMod 1964797) ^ ((1964797-1)/163733) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 1964797 6 ((1964797-1)/163733) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p163733,h163733,True.intro⟩

theorem p2247857 : Nat.Prime 2247857 := by
  apply A154258.KernelPratt.prime_of_checked 2247857 3 [2,2,2,2,13,101,107] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2247857 3 (2247857-1) [false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2247857) ^ ((2247857-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2247857 3 ((2247857-1)/2) [false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2247857) ^ ((2247857-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2247857 3 ((2247857-1)/13) [false,false,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 2247857) ^ ((2247857-1)/101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2247857 3 ((2247857-1)/101) [false,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 2247857) ^ ((2247857-1)/107) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2247857 3 ((2247857-1)/107) [false,false,false,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p13,h13,p101,h101,p107,h107,True.intro⟩

theorem p2899661 : Nat.Prime 2899661 := by
  apply A154258.KernelPratt.prime_of_checked 2899661 2 [2,2,5,144983] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2899661 2 (2899661-1) [false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2899661) ^ ((2899661-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2899661 2 ((2899661-1)/2) [false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2899661) ^ ((2899661-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2899661 2 ((2899661-1)/5) [false,false,true,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h144983 : (2 : ZMod 2899661) ^ ((2899661-1)/144983) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2899661 2 ((2899661-1)/144983) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p144983,h144983,True.intro⟩

theorem p5291707 : Nat.Prime 5291707 := by
  apply A154258.KernelPratt.prime_of_checked 5291707 3 [2,3,7,7,41,439] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5291707 3 (5291707-1) [false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5291707) ^ ((5291707-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5291707 3 ((5291707-1)/2) [true,false,true,true,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5291707) ^ ((5291707-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5291707 3 ((5291707-1)/3) [false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 5291707) ^ ((5291707-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5291707 3 ((5291707-1)/7) [false,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 5291707) ^ ((5291707-1)/41) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5291707 3 ((5291707-1)/41) [false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (3 : ZMod 5291707) ^ ((5291707-1)/439) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5291707 3 ((5291707-1)/439) [false,true,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p7,h7,p7,h7,p41,h41,p439,h439,True.intro⟩

theorem p5722177 : Nat.Prime 5722177 := by
  apply A154258.KernelPratt.prime_of_checked 5722177 5 [2,2,2,2,2,2,3,29803] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5722177 5 (5722177-1) [false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5722177) ^ ((5722177-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5722177 5 ((5722177-1)/2) [false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5722177) ^ ((5722177-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5722177 5 ((5722177-1)/3) [false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29803 : (5 : ZMod 5722177) ^ ((5722177-1)/29803) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5722177 5 ((5722177-1)/29803) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p29803,h29803,True.intro⟩

theorem p5799323 : Nat.Prime 5799323 := by
  apply A154258.KernelPratt.prime_of_checked 5799323 2 [2,2899661] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5799323 2 (5799323-1) [false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5799323) ^ ((5799323-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5799323 2 ((5799323-1)/2) [true,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2899661 : (2 : ZMod 5799323) ^ ((5799323-1)/2899661) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5799323 2 ((5799323-1)/2899661) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2899661,h2899661,True.intro⟩

theorem p6467423 : Nat.Prime 6467423 := by
  apply A154258.KernelPratt.prime_of_checked 6467423 5 [2,13,41,6067] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 6467423 5 (6467423-1) [false,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6467423) ^ ((6467423-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6467423 5 ((6467423-1)/2) [true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 6467423) ^ ((6467423-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6467423 5 ((6467423-1)/13) [false,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 6467423) ^ ((6467423-1)/41) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6467423 5 ((6467423-1)/41) [false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6067 : (5 : ZMod 6467423) ^ ((6467423-1)/6067) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 6467423 5 ((6467423-1)/6067) [false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p13,h13,p41,h41,p6067,h6067,True.intro⟩

theorem p7480127 : Nat.Prime 7480127 := by
  apply A154258.KernelPratt.prime_of_checked 7480127 5 [2,83,45061] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7480127 5 (7480127-1) [false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7480127) ^ ((7480127-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7480127 5 ((7480127-1)/2) [true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 7480127) ^ ((7480127-1)/83) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7480127 5 ((7480127-1)/83) [false,true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45061 : (5 : ZMod 7480127) ^ ((7480127-1)/45061) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7480127 5 ((7480127-1)/45061) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p83,h83,p45061,h45061,True.intro⟩

theorem p7817041 : Nat.Prime 7817041 := by
  apply A154258.KernelPratt.prime_of_checked 7817041 13 [2,2,2,2,3,3,3,5,7,11,47] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7817041 13 (7817041-1) [false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 7817041) ^ ((7817041-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/2) [false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 7817041) ^ ((7817041-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/3) [false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 7817041) ^ ((7817041-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/5) [false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 7817041) ^ ((7817041-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/7) [false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 7817041) ^ ((7817041-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/11) [false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (13 : ZMod 7817041) ^ ((7817041-1)/47) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7817041 13 ((7817041-1)/47) [false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p3,h3,p3,h3,p5,h5,p7,h7,p11,h11,p47,h47,True.intro⟩

theorem p8314223 : Nat.Prime 8314223 := by
  apply A154258.KernelPratt.prime_of_checked 8314223 5 [2,7,7,43,1973] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8314223 5 (8314223-1) [false,true,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8314223) ^ ((8314223-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8314223 5 ((8314223-1)/2) [true,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 8314223) ^ ((8314223-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8314223 5 ((8314223-1)/7) [false,true,false,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 8314223) ^ ((8314223-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8314223 5 ((8314223-1)/43) [false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1973 : (5 : ZMod 8314223) ^ ((8314223-1)/1973) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8314223 5 ((8314223-1)/1973) [false,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p7,h7,p43,h43,p1973,h1973,True.intro⟩

theorem p10697831 : Nat.Prime 10697831 := by
  apply A154258.KernelPratt.prime_of_checked 10697831 7 [2,5,11,13,7481] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 10697831 7 (10697831-1) [false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 10697831) ^ ((10697831-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10697831 7 ((10697831-1)/2) [true,true,false,false,true,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 10697831) ^ ((10697831-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10697831 7 ((10697831-1)/5) [false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 10697831) ^ ((10697831-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10697831 7 ((10697831-1)/11) [false,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 10697831) ^ ((10697831-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10697831 7 ((10697831-1)/13) [false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7481 : (7 : ZMod 10697831) ^ ((10697831-1)/7481) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 10697831 7 ((10697831-1)/7481) [false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p11,h11,p13,h13,p7481,h7481,True.intro⟩

theorem p12934847 : Nat.Prime 12934847 := by
  apply A154258.KernelPratt.prime_of_checked 12934847 5 [2,6467423] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 12934847 5 (12934847-1) [false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 12934847) ^ ((12934847-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12934847 5 ((12934847-1)/2) [true,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6467423 : (5 : ZMod 12934847) ^ ((12934847-1)/6467423) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 12934847 5 ((12934847-1)/6467423) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p6467423,h6467423,True.intro⟩

theorem p14562589 : Nat.Prime 14562589 := by
  apply A154258.KernelPratt.prime_of_checked 14562589 6 [2,2,3,19,23,2777] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 14562589 6 (14562589-1) [false,false,true,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 14562589) ^ ((14562589-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14562589 6 ((14562589-1)/2) [false,true,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 14562589) ^ ((14562589-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14562589 6 ((14562589-1)/3) [false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 14562589) ^ ((14562589-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14562589 6 ((14562589-1)/19) [false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 14562589) ^ ((14562589-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14562589 6 ((14562589-1)/23) [false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2777 : (6 : ZMod 14562589) ^ ((14562589-1)/2777) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14562589 6 ((14562589-1)/2777) [false,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p19,h19,p23,h23,p2777,h2777,True.intro⟩

end A154258.SharpPrimes
