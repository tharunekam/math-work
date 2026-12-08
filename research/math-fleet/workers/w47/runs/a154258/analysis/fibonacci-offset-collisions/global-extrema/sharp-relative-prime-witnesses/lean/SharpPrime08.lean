import Mathlib
import SharpPrime07

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p13499 : Nat.Prime 13499 := by
  apply A154258.KernelPratt.prime_of_checked 13499 6 [2,17,397] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 13499 6 (13499-1) [false,true,false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 13499) ^ ((13499-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13499 6 ((13499-1)/2) [true,false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 13499) ^ ((13499-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13499 6 ((13499-1)/17) [false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (6 : ZMod 13499) ^ ((13499-1)/397) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13499 6 ((13499-1)/397) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p17,h17,p397,h397,True.intro⟩

theorem p13567 : Nat.Prime 13567 := by
  apply A154258.KernelPratt.prime_of_checked 13567 3 [2,3,7,17,19] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 13567 3 (13567-1) [false,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 13567) ^ ((13567-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13567 3 ((13567-1)/2) [true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 13567) ^ ((13567-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13567 3 ((13567-1)/3) [false,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 13567) ^ ((13567-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13567 3 ((13567-1)/7) [false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 13567) ^ ((13567-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13567 3 ((13567-1)/17) [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 13567) ^ ((13567-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13567 3 ((13567-1)/19) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p7,h7,p17,h17,p19,h19,True.intro⟩

theorem p14207 : Nat.Prime 14207 := by
  apply A154258.KernelPratt.prime_of_checked 14207 5 [2,7103] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 14207 5 (14207-1) [false,true,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 14207) ^ ((14207-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14207 5 ((14207-1)/2) [true,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7103 : (5 : ZMod 14207) ^ ((14207-1)/7103) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 14207 5 ((14207-1)/7103) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7103,h7103,True.intro⟩

theorem p17977 : Nat.Prime 17977 := by
  apply A154258.KernelPratt.prime_of_checked 17977 5 [2,2,2,3,7,107] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 17977 5 (17977-1) [false,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 17977) ^ ((17977-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 17977 5 ((17977-1)/2) [false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 17977) ^ ((17977-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 17977 5 ((17977-1)/3) [false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 17977) ^ ((17977-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 17977 5 ((17977-1)/7) [false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 17977) ^ ((17977-1)/107) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 17977 5 ((17977-1)/107) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p7,h7,p107,h107,True.intro⟩

theorem p19013 : Nat.Prime 19013 := by
  apply A154258.KernelPratt.prime_of_checked 19013 2 [2,2,7,7,97] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 19013 2 (19013-1) [false,false,true,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19013) ^ ((19013-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19013 2 ((19013-1)/2) [false,true,false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 19013) ^ ((19013-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19013 2 ((19013-1)/7) [false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 19013) ^ ((19013-1)/97) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19013 2 ((19013-1)/97) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p7,h7,p7,h7,p97,h97,True.intro⟩

theorem p19709 : Nat.Prime 19709 := by
  apply A154258.KernelPratt.prime_of_checked 19709 2 [2,2,13,379] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 19709 2 (19709-1) [false,false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19709) ^ ((19709-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19709 2 ((19709-1)/2) [false,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 19709) ^ ((19709-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19709 2 ((19709-1)/13) [false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 19709) ^ ((19709-1)/379) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19709 2 ((19709-1)/379) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p13,h13,p379,h379,True.intro⟩

theorem p19997 : Nat.Prime 19997 := by
  apply A154258.KernelPratt.prime_of_checked 19997 2 [2,2,4999] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 19997 2 (19997-1) [false,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19997) ^ ((19997-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19997 2 ((19997-1)/2) [false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4999 : (2 : ZMod 19997) ^ ((19997-1)/4999) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19997 2 ((19997-1)/4999) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p4999,h4999,True.intro⟩

theorem p20353 : Nat.Prime 20353 := by
  apply A154258.KernelPratt.prime_of_checked 20353 5 [2,2,2,2,2,2,2,3,53] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 20353 5 (20353-1) [false,false,false,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 20353) ^ ((20353-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 20353 5 ((20353-1)/2) [false,false,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 20353) ^ ((20353-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 20353 5 ((20353-1)/3) [false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 20353) ^ ((20353-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 20353 5 ((20353-1)/53) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p53,h53,True.intro⟩

theorem p22067 : Nat.Prime 22067 := by
  apply A154258.KernelPratt.prime_of_checked 22067 2 [2,11,17,59] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 22067 2 (22067-1) [false,true,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22067) ^ ((22067-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 22067 2 ((22067-1)/2) [true,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 22067) ^ ((22067-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 22067 2 ((22067-1)/11) [false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 22067) ^ ((22067-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 22067 2 ((22067-1)/17) [false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 22067) ^ ((22067-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 22067 2 ((22067-1)/59) [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p11,h11,p17,h17,p59,h59,True.intro⟩

theorem p26393 : Nat.Prime 26393 := by
  apply A154258.KernelPratt.prime_of_checked 26393 3 [2,2,2,3299] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 26393 3 (26393-1) [false,false,false,true,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 26393) ^ ((26393-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 26393 3 ((26393-1)/2) [false,false,true,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3299 : (3 : ZMod 26393) ^ ((26393-1)/3299) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 26393 3 ((26393-1)/3299) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3299,h3299,True.intro⟩

theorem p29803 : Nat.Prime 29803 := by
  apply A154258.KernelPratt.prime_of_checked 29803 7 [2,3,4967] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 29803 7 (29803-1) [false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 29803) ^ ((29803-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 29803 7 ((29803-1)/2) [true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 29803) ^ ((29803-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 29803 7 ((29803-1)/3) [false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4967 : (7 : ZMod 29803) ^ ((29803-1)/4967) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 29803 7 ((29803-1)/4967) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p4967,h4967,True.intro⟩

theorem p30119 : Nat.Prime 30119 := by
  apply A154258.KernelPratt.prime_of_checked 30119 11 [2,11,37,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 30119 11 (30119-1) [false,true,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 30119) ^ ((30119-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30119 11 ((30119-1)/2) [true,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 30119) ^ ((30119-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30119 11 ((30119-1)/11) [false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (11 : ZMod 30119) ^ ((30119-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30119 11 ((30119-1)/37) [false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p11,h11,p37,h37,p37,h37,True.intro⟩

theorem p30881 : Nat.Prime 30881 := by
  apply A154258.KernelPratt.prime_of_checked 30881 3 [2,2,2,2,2,5,193] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 30881 3 (30881-1) [false,false,false,false,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30881) ^ ((30881-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30881 3 ((30881-1)/2) [false,false,false,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 30881) ^ ((30881-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30881 3 ((30881-1)/5) [false,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (3 : ZMod 30881) ^ ((30881-1)/193) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 30881 3 ((30881-1)/193) [false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,p193,h193,True.intro⟩

theorem p31469 : Nat.Prime 31469 := by
  apply A154258.KernelPratt.prime_of_checked 31469 2 [2,2,7867] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 31469 2 (31469-1) [false,false,true,true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 31469) ^ ((31469-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31469 2 ((31469-1)/2) [false,true,true,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7867 : (2 : ZMod 31469) ^ ((31469-1)/7867) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 31469 2 ((31469-1)/7867) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p7867,h7867,True.intro⟩

theorem p35171 : Nat.Prime 35171 := by
  apply A154258.KernelPratt.prime_of_checked 35171 2 [2,5,3517] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 35171 2 (35171-1) [false,true,false,false,false,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 35171) ^ ((35171-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35171 2 ((35171-1)/2) [true,false,false,false,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 35171) ^ ((35171-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35171 2 ((35171-1)/5) [false,true,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3517 : (2 : ZMod 35171) ^ ((35171-1)/3517) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 35171 2 ((35171-1)/3517) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p3517,h3517,True.intro⟩

end A154258.SharpPrimes
