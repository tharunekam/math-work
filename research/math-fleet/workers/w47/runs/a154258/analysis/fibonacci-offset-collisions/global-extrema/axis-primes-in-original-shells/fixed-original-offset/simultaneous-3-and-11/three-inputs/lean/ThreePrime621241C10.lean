import Mathlib
import ThreePrime621241C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime192966814013 : Nat.Prime 192966814013 := by
  apply prime_of_checked 192966814013 2 [2,2,7,74717,92237] (by decide +kernel)
  · exact @power_one 192966814013 2 (192966814013-1) [false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 192966814013)^((192966814013-1)/2) ≠ 1 :=
      @power_ne_one 192966814013 2 ((192966814013-1)/2) [false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 192966814013)^((192966814013-1)/7) ≠ 1 :=
      @power_ne_one 192966814013 2 ((192966814013-1)/7) [false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h74717 : (2 : ZMod 192966814013)^((192966814013-1)/74717) ≠ 1 :=
      @power_ne_one 192966814013 2 ((192966814013-1)/74717) [false,false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h92237 : (2 : ZMod 192966814013)^((192966814013-1)/92237) ≠ 1 :=
      @power_ne_one 192966814013 2 ((192966814013-1)/92237) [false,false,true,true,false,true,false,false,false,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime74717,h74717,prime92237,h92237,True.intro⟩

theorem prime246356516507 : Nat.Prime 246356516507 := by
  apply prime_of_checked 246356516507 2 [2,2803,43945151] (by decide +kernel)
  · exact @power_one 246356516507 2 (246356516507-1) [false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 246356516507)^((246356516507-1)/2) ≠ 1 :=
      @power_ne_one 246356516507 2 ((246356516507-1)/2) [true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2803 : (2 : ZMod 246356516507)^((246356516507-1)/2803) ≠ 1 :=
      @power_ne_one 246356516507 2 ((246356516507-1)/2803) [false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43945151 : (2 : ZMod 246356516507)^((246356516507-1)/43945151) ≠ 1 :=
      @power_ne_one 246356516507 2 ((246356516507-1)/43945151) [false,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2803,h2803,prime43945151,h43945151,True.intro⟩

theorem prime283801645201 : Nat.Prime 283801645201 := by
  apply prime_of_checked 283801645201 11 [2,2,2,2,3,5,5,236501371] (by decide +kernel)
  · exact @power_one 283801645201 11 (283801645201-1) [false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 283801645201)^((283801645201-1)/2) ≠ 1 :=
      @power_ne_one 283801645201 11 ((283801645201-1)/2) [false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 283801645201)^((283801645201-1)/3) ≠ 1 :=
      @power_ne_one 283801645201 11 ((283801645201-1)/3) [false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 283801645201)^((283801645201-1)/5) ≠ 1 :=
      @power_ne_one 283801645201 11 ((283801645201-1)/5) [false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h236501371 : (11 : ZMod 283801645201)^((283801645201-1)/236501371) ≠ 1 :=
      @power_ne_one 283801645201 11 ((283801645201-1)/236501371) [false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime236501371,h236501371,True.intro⟩

theorem prime284936548387 : Nat.Prime 284936548387 := by
  apply prime_of_checked 284936548387 26 [2,3,7,23,294965371] (by decide +kernel)
  · exact @power_one 284936548387 26 (284936548387-1) [false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (26 : ZMod 284936548387)^((284936548387-1)/2) ≠ 1 :=
      @power_ne_one 284936548387 26 ((284936548387-1)/2) [true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (26 : ZMod 284936548387)^((284936548387-1)/3) ≠ 1 :=
      @power_ne_one 284936548387 26 ((284936548387-1)/3) [false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (26 : ZMod 284936548387)^((284936548387-1)/7) ≠ 1 :=
      @power_ne_one 284936548387 26 ((284936548387-1)/7) [false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (26 : ZMod 284936548387)^((284936548387-1)/23) ≠ 1 :=
      @power_ne_one 284936548387 26 ((284936548387-1)/23) [false,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h294965371 : (26 : ZMod 284936548387)^((284936548387-1)/294965371) ≠ 1 :=
      @power_ne_one 284936548387 26 ((284936548387-1)/294965371) [false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime294965371,h294965371,True.intro⟩

theorem prime299670258427 : Nat.Prime 299670258427 := by
  apply prime_of_checked 299670258427 2 [2,3,7,11,11,58966993] (by decide +kernel)
  · exact @power_one 299670258427 2 (299670258427-1) [false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 299670258427)^((299670258427-1)/2) ≠ 1 :=
      @power_ne_one 299670258427 2 ((299670258427-1)/2) [true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 299670258427)^((299670258427-1)/3) ≠ 1 :=
      @power_ne_one 299670258427 2 ((299670258427-1)/3) [false,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 299670258427)^((299670258427-1)/7) ≠ 1 :=
      @power_ne_one 299670258427 2 ((299670258427-1)/7) [false,true,true,false,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 299670258427)^((299670258427-1)/11) ≠ 1 :=
      @power_ne_one 299670258427 2 ((299670258427-1)/11) [false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h58966993 : (2 : ZMod 299670258427)^((299670258427-1)/58966993) ≠ 1 :=
      @power_ne_one 299670258427 2 ((299670258427-1)/58966993) [false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime11,h11,prime58966993,h58966993,True.intro⟩

theorem prime299672754523 : Nat.Prime 299672754523 := by
  apply prime_of_checked 299672754523 3 [2,3,19,419,6273767] (by decide +kernel)
  · exact @power_one 299672754523 3 (299672754523-1) [false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 299672754523)^((299672754523-1)/2) ≠ 1 :=
      @power_ne_one 299672754523 3 ((299672754523-1)/2) [true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 299672754523)^((299672754523-1)/3) ≠ 1 :=
      @power_ne_one 299672754523 3 ((299672754523-1)/3) [false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 299672754523)^((299672754523-1)/19) ≠ 1 :=
      @power_ne_one 299672754523 3 ((299672754523-1)/19) [false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (3 : ZMod 299672754523)^((299672754523-1)/419) ≠ 1 :=
      @power_ne_one 299672754523 3 ((299672754523-1)/419) [false,true,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6273767 : (3 : ZMod 299672754523)^((299672754523-1)/6273767) ≠ 1 :=
      @power_ne_one 299672754523 3 ((299672754523-1)/6273767) [false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime419,h419,prime6273767,h6273767,True.intro⟩

theorem prime299672808371 : Nat.Prime 299672808371 := by
  apply prime_of_checked 299672808371 10 [2,5,13,293,7867493] (by decide +kernel)
  · exact @power_one 299672808371 10 (299672808371-1) [false,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 299672808371)^((299672808371-1)/2) ≠ 1 :=
      @power_ne_one 299672808371 10 ((299672808371-1)/2) [true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 299672808371)^((299672808371-1)/5) ≠ 1 :=
      @power_ne_one 299672808371 10 ((299672808371-1)/5) [false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 299672808371)^((299672808371-1)/13) ≠ 1 :=
      @power_ne_one 299672808371 10 ((299672808371-1)/13) [false,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (10 : ZMod 299672808371)^((299672808371-1)/293) ≠ 1 :=
      @power_ne_one 299672808371 10 ((299672808371-1)/293) [false,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7867493 : (10 : ZMod 299672808371)^((299672808371-1)/7867493) ≠ 1 :=
      @power_ne_one 299672808371 10 ((299672808371-1)/7867493) [false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime293,h293,prime7867493,h7867493,True.intro⟩

theorem prime299672808803 : Nat.Prime 299672808803 := by
  apply prime_of_checked 299672808803 2 [2,233,643074697] (by decide +kernel)
  · exact @power_one 299672808803 2 (299672808803-1) [false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 299672808803)^((299672808803-1)/2) ≠ 1 :=
      @power_ne_one 299672808803 2 ((299672808803-1)/2) [true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 299672808803)^((299672808803-1)/233) ≠ 1 :=
      @power_ne_one 299672808803 2 ((299672808803-1)/233) [false,true,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h643074697 : (2 : ZMod 299672808803)^((299672808803-1)/643074697) ≠ 1 :=
      @power_ne_one 299672808803 2 ((299672808803-1)/643074697) [false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime233,h233,prime643074697,h643074697,True.intro⟩

theorem prime332624068199 : Nat.Prime 332624068199 := by
  apply prime_of_checked 332624068199 11 [2,47,3538553917] (by decide +kernel)
  · exact @power_one 332624068199 11 (332624068199-1) [false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 332624068199)^((332624068199-1)/2) ≠ 1 :=
      @power_ne_one 332624068199 11 ((332624068199-1)/2) [true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (11 : ZMod 332624068199)^((332624068199-1)/47) ≠ 1 :=
      @power_ne_one 332624068199 11 ((332624068199-1)/47) [false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3538553917 : (11 : ZMod 332624068199)^((332624068199-1)/3538553917) ≠ 1 :=
      @power_ne_one 332624068199 11 ((332624068199-1)/3538553917) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime3538553917,h3538553917,True.intro⟩

theorem prime332624088871 : Nat.Prime 332624088871 := by
  apply prime_of_checked 332624088871 3 [2,3,5,3257,3404197] (by decide +kernel)
  · exact @power_one 332624088871 3 (332624088871-1) [false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 332624088871)^((332624088871-1)/2) ≠ 1 :=
      @power_ne_one 332624088871 3 ((332624088871-1)/2) [true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 332624088871)^((332624088871-1)/3) ≠ 1 :=
      @power_ne_one 332624088871 3 ((332624088871-1)/3) [false,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 332624088871)^((332624088871-1)/5) ≠ 1 :=
      @power_ne_one 332624088871 3 ((332624088871-1)/5) [false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3257 : (3 : ZMod 332624088871)^((332624088871-1)/3257) ≠ 1 :=
      @power_ne_one 332624088871 3 ((332624088871-1)/3257) [false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3404197 : (3 : ZMod 332624088871)^((332624088871-1)/3404197) ≠ 1 :=
      @power_ne_one 332624088871 3 ((332624088871-1)/3404197) [false,true,true,true,false,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime3257,h3257,prime3404197,h3404197,True.intro⟩

theorem prime332624088931 : Nat.Prime 332624088931 := by
  apply prime_of_checked 332624088931 7 [2,3,5,7,23,29,2374699] (by decide +kernel)
  · exact @power_one 332624088931 7 (332624088931-1) [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 332624088931)^((332624088931-1)/2) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/2) [true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 332624088931)^((332624088931-1)/3) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/3) [false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 332624088931)^((332624088931-1)/5) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/5) [false,true,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 332624088931)^((332624088931-1)/7) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/7) [false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 332624088931)^((332624088931-1)/23) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/23) [false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 332624088931)^((332624088931-1)/29) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/29) [false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2374699 : (7 : ZMod 332624088931)^((332624088931-1)/2374699) ≠ 1 :=
      @power_ne_one 332624088931 7 ((332624088931-1)/2374699) [false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime23,h23,prime29,h29,prime2374699,h2374699,True.intro⟩

theorem prime347336191567 : Nat.Prime 347336191567 := by
  apply prime_of_checked 347336191567 6 [2,3,3,7,13,29,389,18797] (by decide +kernel)
  · exact @power_one 347336191567 6 (347336191567-1) [false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 347336191567)^((347336191567-1)/2) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/2) [true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 347336191567)^((347336191567-1)/3) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/3) [false,true,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 347336191567)^((347336191567-1)/7) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/7) [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 347336191567)^((347336191567-1)/13) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/13) [false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (6 : ZMod 347336191567)^((347336191567-1)/29) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/29) [false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h389 : (6 : ZMod 347336191567)^((347336191567-1)/389) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/389) [false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18797 : (6 : ZMod 347336191567)^((347336191567-1)/18797) ≠ 1 :=
      @power_ne_one 347336191567 6 ((347336191567-1)/18797) [false,true,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime13,h13,prime29,h29,prime389,h389,prime18797,h18797,True.intro⟩

theorem prime347360320711 : Nat.Prime 347360320711 := by
  apply prime_of_checked 347360320711 15 [2,3,3,5,13,607,489109] (by decide +kernel)
  · exact @power_one 347360320711 15 (347360320711-1) [false,true,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 347360320711)^((347360320711-1)/2) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/2) [true,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 347360320711)^((347360320711-1)/3) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/3) [false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 347360320711)^((347360320711-1)/5) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/5) [false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (15 : ZMod 347360320711)^((347360320711-1)/13) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/13) [false,true,true,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h607 : (15 : ZMod 347360320711)^((347360320711-1)/607) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/607) [false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h489109 : (15 : ZMod 347360320711)^((347360320711-1)/489109) ≠ 1 :=
      @power_ne_one 347360320711 15 ((347360320711-1)/489109) [false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime13,h13,prime607,h607,prime489109,h489109,True.intro⟩

theorem prime347360342603 : Nat.Prime 347360342603 := by
  apply prime_of_checked 347360342603 2 [2,7,13,31,557,110533] (by decide +kernel)
  · exact @power_one 347360342603 2 (347360342603-1) [false,true,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 347360342603)^((347360342603-1)/2) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/2) [true,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 347360342603)^((347360342603-1)/7) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/7) [false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 347360342603)^((347360342603-1)/13) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/13) [false,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 347360342603)^((347360342603-1)/31) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/31) [false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (2 : ZMod 347360342603)^((347360342603-1)/557) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/557) [false,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h110533 : (2 : ZMod 347360342603)^((347360342603-1)/110533) ≠ 1 :=
      @power_ne_one 347360342603 2 ((347360342603-1)/110533) [false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime13,h13,prime31,h31,prime557,h557,prime110533,h110533,True.intro⟩

theorem prime347360347787 : Nat.Prime 347360347787 := by
  apply prime_of_checked 347360347787 2 [2,173,4567,219823] (by decide +kernel)
  · exact @power_one 347360347787 2 (347360347787-1) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 347360347787)^((347360347787-1)/2) ≠ 1 :=
      @power_ne_one 347360347787 2 ((347360347787-1)/2) [true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 347360347787)^((347360347787-1)/173) ≠ 1 :=
      @power_ne_one 347360347787 2 ((347360347787-1)/173) [false,true,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4567 : (2 : ZMod 347360347787)^((347360347787-1)/4567) ≠ 1 :=
      @power_ne_one 347360347787 2 ((347360347787-1)/4567) [false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h219823 : (2 : ZMod 347360347787)^((347360347787-1)/219823) ≠ 1 :=
      @power_ne_one 347360347787 2 ((347360347787-1)/219823) [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime173,h173,prime4567,h4567,prime219823,h219823,True.intro⟩

theorem prime347360348983 : Nat.Prime 347360348983 := by
  apply prime_of_checked 347360348983 5 [2,3,196751,294247] (by decide +kernel)
  · exact @power_one 347360348983 5 (347360348983-1) [false,true,true,false,true,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 347360348983)^((347360348983-1)/2) ≠ 1 :=
      @power_ne_one 347360348983 5 ((347360348983-1)/2) [true,true,false,true,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 347360348983)^((347360348983-1)/3) ≠ 1 :=
      @power_ne_one 347360348983 5 ((347360348983-1)/3) [false,true,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h196751 : (5 : ZMod 347360348983)^((347360348983-1)/196751) ≠ 1 :=
      @power_ne_one 347360348983 5 ((347360348983-1)/196751) [false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h294247 : (5 : ZMod 347360348983)^((347360348983-1)/294247) ≠ 1 :=
      @power_ne_one 347360348983 5 ((347360348983-1)/294247) [false,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime196751,h196751,prime294247,h294247,True.intro⟩

theorem prime352989079249 : Nat.Prime 352989079249 := by
  apply prime_of_checked 352989079249 29 [2,2,2,2,3,13,19,29773033] (by decide +kernel)
  · exact @power_one 352989079249 29 (352989079249-1) [false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (29 : ZMod 352989079249)^((352989079249-1)/2) ≠ 1 :=
      @power_ne_one 352989079249 29 ((352989079249-1)/2) [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (29 : ZMod 352989079249)^((352989079249-1)/3) ≠ 1 :=
      @power_ne_one 352989079249 29 ((352989079249-1)/3) [false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (29 : ZMod 352989079249)^((352989079249-1)/13) ≠ 1 :=
      @power_ne_one 352989079249 29 ((352989079249-1)/13) [false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (29 : ZMod 352989079249)^((352989079249-1)/19) ≠ 1 :=
      @power_ne_one 352989079249 29 ((352989079249-1)/19) [false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29773033 : (29 : ZMod 352989079249)^((352989079249-1)/29773033) ≠ 1 :=
      @power_ne_one 352989079249 29 ((352989079249-1)/29773033) [false,false,false,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime19,h19,prime29773033,h29773033,True.intro⟩

theorem prime364754145361 : Nat.Prime 364754145361 := by
  apply prime_of_checked 364754145361 13 [2,2,2,2,3,5,11,138164449] (by decide +kernel)
  · exact @power_one 364754145361 13 (364754145361-1) [false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 364754145361)^((364754145361-1)/2) ≠ 1 :=
      @power_ne_one 364754145361 13 ((364754145361-1)/2) [false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 364754145361)^((364754145361-1)/3) ≠ 1 :=
      @power_ne_one 364754145361 13 ((364754145361-1)/3) [false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 364754145361)^((364754145361-1)/5) ≠ 1 :=
      @power_ne_one 364754145361 13 ((364754145361-1)/5) [false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 364754145361)^((364754145361-1)/11) ≠ 1 :=
      @power_ne_one 364754145361 13 ((364754145361-1)/11) [false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h138164449 : (13 : ZMod 364754145361)^((364754145361-1)/138164449) ≠ 1 :=
      @power_ne_one 364754145361 13 ((364754145361-1)/138164449) [false,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime138164449,h138164449,True.intro⟩

theorem prime365529603793 : Nat.Prime 365529603793 := by
  apply prime_of_checked 365529603793 5 [2,2,2,2,3,2749,2770171] (by decide +kernel)
  · exact @power_one 365529603793 5 (365529603793-1) [false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 365529603793)^((365529603793-1)/2) ≠ 1 :=
      @power_ne_one 365529603793 5 ((365529603793-1)/2) [false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 365529603793)^((365529603793-1)/3) ≠ 1 :=
      @power_ne_one 365529603793 5 ((365529603793-1)/3) [false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2749 : (5 : ZMod 365529603793)^((365529603793-1)/2749) ≠ 1 :=
      @power_ne_one 365529603793 5 ((365529603793-1)/2749) [false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2770171 : (5 : ZMod 365529603793)^((365529603793-1)/2770171) ≠ 1 :=
      @power_ne_one 365529603793 5 ((365529603793-1)/2770171) [false,false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2749,h2749,prime2770171,h2770171,True.intro⟩

theorem prime365557888273 : Nat.Prime 365557888273 := by
  apply prime_of_checked 365557888273 15 [2,2,2,2,3,823,9253693] (by decide +kernel)
  · exact @power_one 365557888273 15 (365557888273-1) [false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 365557888273)^((365557888273-1)/2) ≠ 1 :=
      @power_ne_one 365557888273 15 ((365557888273-1)/2) [false,false,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 365557888273)^((365557888273-1)/3) ≠ 1 :=
      @power_ne_one 365557888273 15 ((365557888273-1)/3) [false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h823 : (15 : ZMod 365557888273)^((365557888273-1)/823) ≠ 1 :=
      @power_ne_one 365557888273 15 ((365557888273-1)/823) [false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9253693 : (15 : ZMod 365557888273)^((365557888273-1)/9253693) ≠ 1 :=
      @power_ne_one 365557888273 15 ((365557888273-1)/9253693) [false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime823,h823,prime9253693,h9253693,True.intro⟩

theorem prime365574394841 : Nat.Prime 365574394841 := by
  apply prime_of_checked 365574394841 3 [2,2,2,5,9139359871] (by decide +kernel)
  · exact @power_one 365574394841 3 (365574394841-1) [false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 365574394841)^((365574394841-1)/2) ≠ 1 :=
      @power_ne_one 365574394841 3 ((365574394841-1)/2) [false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 365574394841)^((365574394841-1)/5) ≠ 1 :=
      @power_ne_one 365574394841 3 ((365574394841-1)/5) [false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9139359871 : (3 : ZMod 365574394841)^((365574394841-1)/9139359871) ≠ 1 :=
      @power_ne_one 365574394841 3 ((365574394841-1)/9139359871) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime9139359871,h9139359871,True.intro⟩

theorem prime365574394849 : Nat.Prime 365574394849 := by
  apply prime_of_checked 365574394849 17 [2,2,2,2,2,3,13,292928201] (by decide +kernel)
  · exact @power_one 365574394849 17 (365574394849-1) [false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 365574394849)^((365574394849-1)/2) ≠ 1 :=
      @power_ne_one 365574394849 17 ((365574394849-1)/2) [false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 365574394849)^((365574394849-1)/3) ≠ 1 :=
      @power_ne_one 365574394849 17 ((365574394849-1)/3) [false,false,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 365574394849)^((365574394849-1)/13) ≠ 1 :=
      @power_ne_one 365574394849 17 ((365574394849-1)/13) [false,false,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h292928201 : (17 : ZMod 365574394849)^((365574394849-1)/292928201) ≠ 1 :=
      @power_ne_one 365574394849 17 ((365574394849-1)/292928201) [false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime292928201,h292928201,True.intro⟩

theorem prime365575314721 : Nat.Prime 365575314721 := by
  apply prime_of_checked 365575314721 19 [2,2,2,2,2,3,5,7,11,181,54647] (by decide +kernel)
  · exact @power_one 365575314721 19 (365575314721-1) [false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 365575314721)^((365575314721-1)/2) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/2) [false,false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 365575314721)^((365575314721-1)/3) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/3) [false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 365575314721)^((365575314721-1)/5) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/5) [false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (19 : ZMod 365575314721)^((365575314721-1)/7) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/7) [false,false,false,false,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (19 : ZMod 365575314721)^((365575314721-1)/11) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/11) [false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (19 : ZMod 365575314721)^((365575314721-1)/181) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/181) [false,false,false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h54647 : (19 : ZMod 365575314721)^((365575314721-1)/54647) ≠ 1 :=
      @power_ne_one 365575314721 19 ((365575314721-1)/54647) [false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime11,h11,prime181,h181,prime54647,h54647,True.intro⟩

theorem prime365575368577 : Nat.Prime 365575368577 := by
  apply prime_of_checked 365575368577 7 [2,2,2,2,2,2,2,3,11,109,794011] (by decide +kernel)
  · exact @power_one 365575368577 7 (365575368577-1) [false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 365575368577)^((365575368577-1)/2) ≠ 1 :=
      @power_ne_one 365575368577 7 ((365575368577-1)/2) [false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 365575368577)^((365575368577-1)/3) ≠ 1 :=
      @power_ne_one 365575368577 7 ((365575368577-1)/3) [false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 365575368577)^((365575368577-1)/11) ≠ 1 :=
      @power_ne_one 365575368577 7 ((365575368577-1)/11) [false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (7 : ZMod 365575368577)^((365575368577-1)/109) ≠ 1 :=
      @power_ne_one 365575368577 7 ((365575368577-1)/109) [false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h794011 : (7 : ZMod 365575368577)^((365575368577-1)/794011) ≠ 1 :=
      @power_ne_one 365575368577 7 ((365575368577-1)/794011) [false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime109,h109,prime794011,h794011,True.intro⟩

theorem prime370936205347 : Nat.Prime 370936205347 := by
  apply prime_of_checked 370936205347 2 [2,3,7,23,103,929,4013] (by decide +kernel)
  · exact @power_one 370936205347 2 (370936205347-1) [false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 370936205347)^((370936205347-1)/2) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/2) [true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 370936205347)^((370936205347-1)/3) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/3) [false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 370936205347)^((370936205347-1)/7) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/7) [false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 370936205347)^((370936205347-1)/23) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/23) [false,true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 370936205347)^((370936205347-1)/103) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/103) [false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h929 : (2 : ZMod 370936205347)^((370936205347-1)/929) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/929) [false,true,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4013 : (2 : ZMod 370936205347)^((370936205347-1)/4013) ≠ 1 :=
      @power_ne_one 370936205347 2 ((370936205347-1)/4013) [false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime103,h103,prime929,h929,prime4013,h4013,True.intro⟩

theorem prime371140873673 : Nat.Prime 371140873673 := by
  apply prime_of_checked 371140873673 3 [2,2,2,107,2777,156131] (by decide +kernel)
  · exact @power_one 371140873673 3 (371140873673-1) [false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 371140873673)^((371140873673-1)/2) ≠ 1 :=
      @power_ne_one 371140873673 3 ((371140873673-1)/2) [false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 371140873673)^((371140873673-1)/107) ≠ 1 :=
      @power_ne_one 371140873673 3 ((371140873673-1)/107) [false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2777 : (3 : ZMod 371140873673)^((371140873673-1)/2777) ≠ 1 :=
      @power_ne_one 371140873673 3 ((371140873673-1)/2777) [false,false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h156131 : (3 : ZMod 371140873673)^((371140873673-1)/156131) ≠ 1 :=
      @power_ne_one 371140873673 3 ((371140873673-1)/156131) [false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,prime2777,h2777,prime156131,h156131,True.intro⟩

theorem prime371204117059 : Nat.Prime 371204117059 := by
  apply prime_of_checked 371204117059 2 [2,3,61867352843] (by decide +kernel)
  · exact @power_one 371204117059 2 (371204117059-1) [false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 371204117059)^((371204117059-1)/2) ≠ 1 :=
      @power_ne_one 371204117059 2 ((371204117059-1)/2) [true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 371204117059)^((371204117059-1)/3) ≠ 1 :=
      @power_ne_one 371204117059 2 ((371204117059-1)/3) [false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61867352843 : (2 : ZMod 371204117059)^((371204117059-1)/61867352843) ≠ 1 :=
      @power_ne_one 371204117059 2 ((371204117059-1)/61867352843) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime61867352843,h61867352843,True.intro⟩

theorem prime373347434011 : Nat.Prime 373347434011 := by
  apply prime_of_checked 373347434011 3 [2,3,5,19843,627169] (by decide +kernel)
  · exact @power_one 373347434011 3 (373347434011-1) [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 373347434011)^((373347434011-1)/2) ≠ 1 :=
      @power_ne_one 373347434011 3 ((373347434011-1)/2) [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 373347434011)^((373347434011-1)/3) ≠ 1 :=
      @power_ne_one 373347434011 3 ((373347434011-1)/3) [false,true,true,true,true,false,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 373347434011)^((373347434011-1)/5) ≠ 1 :=
      @power_ne_one 373347434011 3 ((373347434011-1)/5) [false,true,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19843 : (3 : ZMod 373347434011)^((373347434011-1)/19843) ≠ 1 :=
      @power_ne_one 373347434011 3 ((373347434011-1)/19843) [false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h627169 : (3 : ZMod 373347434011)^((373347434011-1)/627169) ≠ 1 :=
      @power_ne_one 373347434011 3 ((373347434011-1)/627169) [false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19843,h19843,prime627169,h627169,True.intro⟩

theorem prime373354111063 : Nat.Prime 373354111063 := by
  apply prime_of_checked 373354111063 5 [2,3,3,31,669093389] (by decide +kernel)
  · exact @power_one 373354111063 5 (373354111063-1) [false,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 373354111063)^((373354111063-1)/2) ≠ 1 :=
      @power_ne_one 373354111063 5 ((373354111063-1)/2) [true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 373354111063)^((373354111063-1)/3) ≠ 1 :=
      @power_ne_one 373354111063 5 ((373354111063-1)/3) [false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 373354111063)^((373354111063-1)/31) ≠ 1 :=
      @power_ne_one 373354111063 5 ((373354111063-1)/31) [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h669093389 : (5 : ZMod 373354111063)^((373354111063-1)/669093389) ≠ 1 :=
      @power_ne_one 373354111063 5 ((373354111063-1)/669093389) [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime31,h31,prime669093389,h669093389,True.intro⟩

theorem prime378041823119 : Nat.Prime 378041823119 := by
  apply prime_of_checked 378041823119 7 [2,1753,107827103] (by decide +kernel)
  · exact @power_one 378041823119 7 (378041823119-1) [false,true,true,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 378041823119)^((378041823119-1)/2) ≠ 1 :=
      @power_ne_one 378041823119 7 ((378041823119-1)/2) [true,true,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1753 : (7 : ZMod 378041823119)^((378041823119-1)/1753) ≠ 1 :=
      @power_ne_one 378041823119 7 ((378041823119-1)/1753) [false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107827103 : (7 : ZMod 378041823119)^((378041823119-1)/107827103) ≠ 1 :=
      @power_ne_one 378041823119 7 ((378041823119-1)/107827103) [false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1753,h1753,prime107827103,h107827103,True.intro⟩

theorem prime378154960979 : Nat.Prime 378154960979 := by
  apply prime_of_checked 378154960979 2 [2,557,339456877] (by decide +kernel)
  · exact @power_one 378154960979 2 (378154960979-1) [false,true,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 378154960979)^((378154960979-1)/2) ≠ 1 :=
      @power_ne_one 378154960979 2 ((378154960979-1)/2) [true,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (2 : ZMod 378154960979)^((378154960979-1)/557) ≠ 1 :=
      @power_ne_one 378154960979 2 ((378154960979-1)/557) [false,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h339456877 : (2 : ZMod 378154960979)^((378154960979-1)/339456877) ≠ 1 :=
      @power_ne_one 378154960979 2 ((378154960979-1)/339456877) [false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime557,h557,prime339456877,h339456877,True.intro⟩

theorem prime378161638031 : Nat.Prime 378161638031 := by
  apply prime_of_checked 378161638031 7 [2,5,11,3437833073] (by decide +kernel)
  · exact @power_one 378161638031 7 (378161638031-1) [false,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 378161638031)^((378161638031-1)/2) ≠ 1 :=
      @power_ne_one 378161638031 7 ((378161638031-1)/2) [true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 378161638031)^((378161638031-1)/5) ≠ 1 :=
      @power_ne_one 378161638031 7 ((378161638031-1)/5) [false,true,true,false,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 378161638031)^((378161638031-1)/11) ≠ 1 :=
      @power_ne_one 378161638031 7 ((378161638031-1)/11) [false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3437833073 : (7 : ZMod 378161638031)^((378161638031-1)/3437833073) ≠ 1 :=
      @power_ne_one 378161638031 7 ((378161638031-1)/3437833073) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime3437833073,h3437833073,True.intro⟩

theorem prime380311618513 : Nat.Prime 380311618513 := by
  apply prime_of_checked 380311618513 5 [2,2,2,2,3,7,1131879817] (by decide +kernel)
  · exact @power_one 380311618513 5 (380311618513-1) [false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 380311618513)^((380311618513-1)/2) ≠ 1 :=
      @power_ne_one 380311618513 5 ((380311618513-1)/2) [false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 380311618513)^((380311618513-1)/3) ≠ 1 :=
      @power_ne_one 380311618513 5 ((380311618513-1)/3) [false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 380311618513)^((380311618513-1)/7) ≠ 1 :=
      @power_ne_one 380311618513 5 ((380311618513-1)/7) [false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1131879817 : (5 : ZMod 380311618513)^((380311618513-1)/1131879817) ≠ 1 :=
      @power_ne_one 380311618513 5 ((380311618513-1)/1131879817) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime1131879817,h1131879817,True.intro⟩

theorem prime380311628857 : Nat.Prime 380311628857 := by
  apply prime_of_checked 380311628857 5 [2,2,2,3,67,236512207] (by decide +kernel)
  · exact @power_one 380311628857 5 (380311628857-1) [false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 380311628857)^((380311628857-1)/2) ≠ 1 :=
      @power_ne_one 380311628857 5 ((380311628857-1)/2) [false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 380311628857)^((380311628857-1)/3) ≠ 1 :=
      @power_ne_one 380311628857 5 ((380311628857-1)/3) [false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 380311628857)^((380311628857-1)/67) ≠ 1 :=
      @power_ne_one 380311628857 5 ((380311628857-1)/67) [false,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h236512207 : (5 : ZMod 380311628857)^((380311628857-1)/236512207) ≠ 1 :=
      @power_ne_one 380311628857 5 ((380311628857-1)/236512207) [false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime67,h67,prime236512207,h236512207,True.intro⟩

theorem prime380311629323 : Nat.Prime 380311629323 := by
  apply prime_of_checked 380311629323 2 [2,190155814661] (by decide +kernel)
  · exact @power_one 380311629323 2 (380311629323-1) [false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 380311629323)^((380311629323-1)/2) ≠ 1 :=
      @power_ne_one 380311629323 2 ((380311629323-1)/2) [true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h190155814661 : (2 : ZMod 380311629323)^((380311629323-1)/190155814661) ≠ 1 :=
      @power_ne_one 380311629323 2 ((380311629323-1)/190155814661) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime190155814661,h190155814661,True.intro⟩

theorem prime382969164947 : Nat.Prime 382969164947 := by
  apply prime_of_checked 382969164947 2 [2,17,29,388406861] (by decide +kernel)
  · exact @power_one 382969164947 2 (382969164947-1) [false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 382969164947)^((382969164947-1)/2) ≠ 1 :=
      @power_ne_one 382969164947 2 ((382969164947-1)/2) [true,false,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 382969164947)^((382969164947-1)/17) ≠ 1 :=
      @power_ne_one 382969164947 2 ((382969164947-1)/17) [false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 382969164947)^((382969164947-1)/29) ≠ 1 :=
      @power_ne_one 382969164947 2 ((382969164947-1)/29) [false,true,false,true,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h388406861 : (2 : ZMod 382969164947)^((382969164947-1)/388406861) ≠ 1 :=
      @power_ne_one 382969164947 2 ((382969164947-1)/388406861) [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime29,h29,prime388406861,h388406861,True.intro⟩

theorem prime383766230843 : Nat.Prime 383766230843 := by
  apply prime_of_checked 383766230843 2 [2,1511,5323,23857] (by decide +kernel)
  · exact @power_one 383766230843 2 (383766230843-1) [false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 383766230843)^((383766230843-1)/2) ≠ 1 :=
      @power_ne_one 383766230843 2 ((383766230843-1)/2) [true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (2 : ZMod 383766230843)^((383766230843-1)/1511) ≠ 1 :=
      @power_ne_one 383766230843 2 ((383766230843-1)/1511) [false,true,true,false,true,true,false,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5323 : (2 : ZMod 383766230843)^((383766230843-1)/5323) ≠ 1 :=
      @power_ne_one 383766230843 2 ((383766230843-1)/5323) [false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23857 : (2 : ZMod 383766230843)^((383766230843-1)/23857) ≠ 1 :=
      @power_ne_one 383766230843 2 ((383766230843-1)/23857) [false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1511,h1511,prime5323,h5323,prime23857,h23857,True.intro⟩

theorem prime383790070849 : Nat.Prime 383790070849 := by
  apply prime_of_checked 383790070849 14 [2,2,2,2,2,2,3,1998906619] (by decide +kernel)
  · exact @power_one 383790070849 14 (383790070849-1) [false,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 383790070849)^((383790070849-1)/2) ≠ 1 :=
      @power_ne_one 383790070849 14 ((383790070849-1)/2) [false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 383790070849)^((383790070849-1)/3) ≠ 1 :=
      @power_ne_one 383790070849 14 ((383790070849-1)/3) [false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1998906619 : (14 : ZMod 383790070849)^((383790070849-1)/1998906619) ≠ 1 :=
      @power_ne_one 383790070849 14 ((383790070849-1)/1998906619) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1998906619,h1998906619,True.intro⟩

theorem prime383790370949 : Nat.Prime 383790370949 := by
  apply prime_of_checked 383790370949 2 [2,2,301013,318749] (by decide +kernel)
  · exact @power_one 383790370949 2 (383790370949-1) [false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 383790370949)^((383790370949-1)/2) ≠ 1 :=
      @power_ne_one 383790370949 2 ((383790370949-1)/2) [false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h301013 : (2 : ZMod 383790370949)^((383790370949-1)/301013) ≠ 1 :=
      @power_ne_one 383790370949 2 ((383790370949-1)/301013) [false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h318749 : (2 : ZMod 383790370949)^((383790370949-1)/318749) ≠ 1 :=
      @power_ne_one 383790370949 2 ((383790370949-1)/318749) [false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime301013,h301013,prime318749,h318749,True.intro⟩

theorem prime383790388307 : Nat.Prime 383790388307 := by
  apply prime_of_checked 383790388307 2 [2,13,23,83,89,283,307] (by decide +kernel)
  · exact @power_one 383790388307 2 (383790388307-1) [false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 383790388307)^((383790388307-1)/2) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/2) [true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 383790388307)^((383790388307-1)/13) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/13) [false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 383790388307)^((383790388307-1)/23) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/23) [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 383790388307)^((383790388307-1)/83) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/83) [false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 383790388307)^((383790388307-1)/89) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/89) [false,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (2 : ZMod 383790388307)^((383790388307-1)/283) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/283) [false,true,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 383790388307)^((383790388307-1)/307) ≠ 1 :=
      @power_ne_one 383790388307 2 ((383790388307-1)/307) [false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime23,h23,prime83,h83,prime89,h89,prime283,h283,prime307,h307,True.intro⟩

end A154258.ThreePrime621241
