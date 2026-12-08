import Mathlib
import ThreePrime649529C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime479 : Nat.Prime 479 := by
  apply prime_of_checked 479 13 [2,239] (by decide +kernel)
  · exact @power_one 479 13 (479-1) [false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 479)^((479-1)/2) ≠ 1 :=
      @power_ne_one 479 13 ((479-1)/2) [true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (13 : ZMod 479)^((479-1)/239) ≠ 1 :=
      @power_ne_one 479 13 ((479-1)/239) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime239,h239,True.intro⟩

theorem prime491 : Nat.Prime 491 := by
  apply prime_of_checked 491 2 [2,5,7,7] (by decide +kernel)
  · exact @power_one 491 2 (491-1) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 491)^((491-1)/2) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/2) [true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 491)^((491-1)/5) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/5) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 491)^((491-1)/7) ≠ 1 :=
      @power_ne_one 491 2 ((491-1)/7) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime7,h7,True.intro⟩

theorem prime499 : Nat.Prime 499 := by
  apply prime_of_checked 499 7 [2,3,83] (by decide +kernel)
  · exact @power_one 499 7 (499-1) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 499)^((499-1)/2) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/2) [true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 499)^((499-1)/3) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/3) [false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 499)^((499-1)/83) ≠ 1 :=
      @power_ne_one 499 7 ((499-1)/83) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime83,h83,True.intro⟩

theorem prime523 : Nat.Prime 523 := by
  apply prime_of_checked 523 2 [2,3,3,29] (by decide +kernel)
  · exact @power_one 523 2 (523-1) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 523)^((523-1)/2) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/2) [true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 523)^((523-1)/3) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/3) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 523)^((523-1)/29) ≠ 1 :=
      @power_ne_one 523 2 ((523-1)/29) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime571 : Nat.Prime 571 := by
  apply prime_of_checked 571 3 [2,3,5,19] (by decide +kernel)
  · exact @power_one 571 3 (571-1) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 571)^((571-1)/2) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/2) [true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 571)^((571-1)/3) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/3) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 571)^((571-1)/5) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/5) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 571)^((571-1)/19) ≠ 1 :=
      @power_ne_one 571 3 ((571-1)/19) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19,h19,True.intro⟩

theorem prime577 : Nat.Prime 577 := by
  apply prime_of_checked 577 5 [2,2,2,2,2,2,3,3] (by decide +kernel)
  · exact @power_one 577 5 (577-1) [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 577)^((577-1)/2) ≠ 1 :=
      @power_ne_one 577 5 ((577-1)/2) [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 577)^((577-1)/3) ≠ 1 :=
      @power_ne_one 577 5 ((577-1)/3) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,True.intro⟩

theorem prime587 : Nat.Prime 587 := by
  apply prime_of_checked 587 2 [2,293] (by decide +kernel)
  · exact @power_one 587 2 (587-1) [false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 587)^((587-1)/2) ≠ 1 :=
      @power_ne_one 587 2 ((587-1)/2) [true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 587)^((587-1)/293) ≠ 1 :=
      @power_ne_one 587 2 ((587-1)/293) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime293,h293,True.intro⟩

theorem prime599 : Nat.Prime 599 := by
  apply prime_of_checked 599 7 [2,13,23] (by decide +kernel)
  · exact @power_one 599 7 (599-1) [false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 599)^((599-1)/2) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/2) [true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 599)^((599-1)/13) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/13) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 599)^((599-1)/23) ≠ 1 :=
      @power_ne_one 599 7 ((599-1)/23) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime23,h23,True.intro⟩

theorem prime613 : Nat.Prime 613 := by
  apply prime_of_checked 613 2 [2,2,3,3,17] (by decide +kernel)
  · exact @power_one 613 2 (613-1) [false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 613)^((613-1)/2) ≠ 1 :=
      @power_ne_one 613 2 ((613-1)/2) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 613)^((613-1)/3) ≠ 1 :=
      @power_ne_one 613 2 ((613-1)/3) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 613)^((613-1)/17) ≠ 1 :=
      @power_ne_one 613 2 ((613-1)/17) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

theorem prime643 : Nat.Prime 643 := by
  apply prime_of_checked 643 11 [2,3,107] (by decide +kernel)
  · exact @power_one 643 11 (643-1) [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 643)^((643-1)/2) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/2) [true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 643)^((643-1)/3) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/3) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 643)^((643-1)/107) ≠ 1 :=
      @power_ne_one 643 11 ((643-1)/107) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime107,h107,True.intro⟩

theorem prime647 : Nat.Prime 647 := by
  apply prime_of_checked 647 5 [2,17,19] (by decide +kernel)
  · exact @power_one 647 5 (647-1) [false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 647)^((647-1)/2) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/2) [true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 647)^((647-1)/17) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/17) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 647)^((647-1)/19) ≠ 1 :=
      @power_ne_one 647 5 ((647-1)/19) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime19,h19,True.intro⟩

theorem prime653 : Nat.Prime 653 := by
  apply prime_of_checked 653 2 [2,2,163] (by decide +kernel)
  · exact @power_one 653 2 (653-1) [false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 653)^((653-1)/2) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/2) [false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 653)^((653-1)/163) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/163) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime163,h163,True.intro⟩

theorem prime659 : Nat.Prime 659 := by
  apply prime_of_checked 659 2 [2,7,47] (by decide +kernel)
  · exact @power_one 659 2 (659-1) [false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 659)^((659-1)/2) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/2) [true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 659)^((659-1)/7) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/7) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 659)^((659-1)/47) ≠ 1 :=
      @power_ne_one 659 2 ((659-1)/47) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime47,h47,True.intro⟩

theorem prime661 : Nat.Prime 661 := by
  apply prime_of_checked 661 2 [2,2,3,5,11] (by decide +kernel)
  · exact @power_one 661 2 (661-1) [false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 661)^((661-1)/2) ≠ 1 :=
      @power_ne_one 661 2 ((661-1)/2) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 661)^((661-1)/3) ≠ 1 :=
      @power_ne_one 661 2 ((661-1)/3) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 661)^((661-1)/5) ≠ 1 :=
      @power_ne_one 661 2 ((661-1)/5) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 661)^((661-1)/11) ≠ 1 :=
      @power_ne_one 661 2 ((661-1)/11) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,True.intro⟩

theorem prime673 : Nat.Prime 673 := by
  apply prime_of_checked 673 5 [2,2,2,2,2,3,7] (by decide +kernel)
  · exact @power_one 673 5 (673-1) [false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 673)^((673-1)/2) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/2) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 673)^((673-1)/3) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/3) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 673)^((673-1)/7) ≠ 1 :=
      @power_ne_one 673 5 ((673-1)/7) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,True.intro⟩

theorem prime677 : Nat.Prime 677 := by
  apply prime_of_checked 677 2 [2,2,13,13] (by decide +kernel)
  · exact @power_one 677 2 (677-1) [false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 677)^((677-1)/2) ≠ 1 :=
      @power_ne_one 677 2 ((677-1)/2) [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 677)^((677-1)/13) ≠ 1 :=
      @power_ne_one 677 2 ((677-1)/13) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime13,h13,True.intro⟩

theorem prime683 : Nat.Prime 683 := by
  apply prime_of_checked 683 5 [2,11,31] (by decide +kernel)
  · exact @power_one 683 5 (683-1) [false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 683)^((683-1)/2) ≠ 1 :=
      @power_ne_one 683 5 ((683-1)/2) [true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 683)^((683-1)/11) ≠ 1 :=
      @power_ne_one 683 5 ((683-1)/11) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 683)^((683-1)/31) ≠ 1 :=
      @power_ne_one 683 5 ((683-1)/31) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime31,h31,True.intro⟩

theorem prime691 : Nat.Prime 691 := by
  apply prime_of_checked 691 3 [2,3,5,23] (by decide +kernel)
  · exact @power_one 691 3 (691-1) [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 691)^((691-1)/2) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/2) [true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 691)^((691-1)/3) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/3) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 691)^((691-1)/5) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/5) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 691)^((691-1)/23) ≠ 1 :=
      @power_ne_one 691 3 ((691-1)/23) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime23,h23,True.intro⟩

theorem prime701 : Nat.Prime 701 := by
  apply prime_of_checked 701 2 [2,2,5,5,7] (by decide +kernel)
  · exact @power_one 701 2 (701-1) [false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 701)^((701-1)/2) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/2) [false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 701)^((701-1)/5) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/5) [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 701)^((701-1)/7) ≠ 1 :=
      @power_ne_one 701 2 ((701-1)/7) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

theorem prime709 : Nat.Prime 709 := by
  apply prime_of_checked 709 2 [2,2,3,59] (by decide +kernel)
  · exact @power_one 709 2 (709-1) [false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 709)^((709-1)/2) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/2) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 709)^((709-1)/3) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/3) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 709)^((709-1)/59) ≠ 1 :=
      @power_ne_one 709 2 ((709-1)/59) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime59,h59,True.intro⟩

theorem prime739 : Nat.Prime 739 := by
  apply prime_of_checked 739 3 [2,3,3,41] (by decide +kernel)
  · exact @power_one 739 3 (739-1) [false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 739)^((739-1)/2) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/2) [true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 739)^((739-1)/3) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/3) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 739)^((739-1)/41) ≠ 1 :=
      @power_ne_one 739 3 ((739-1)/41) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime41,h41,True.intro⟩

theorem prime761 : Nat.Prime 761 := by
  apply prime_of_checked 761 6 [2,2,2,5,19] (by decide +kernel)
  · exact @power_one 761 6 (761-1) [false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 761)^((761-1)/2) ≠ 1 :=
      @power_ne_one 761 6 ((761-1)/2) [false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 761)^((761-1)/5) ≠ 1 :=
      @power_ne_one 761 6 ((761-1)/5) [false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 761)^((761-1)/19) ≠ 1 :=
      @power_ne_one 761 6 ((761-1)/19) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime19,h19,True.intro⟩

theorem prime787 : Nat.Prime 787 := by
  apply prime_of_checked 787 2 [2,3,131] (by decide +kernel)
  · exact @power_one 787 2 (787-1) [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 787)^((787-1)/2) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/2) [true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 787)^((787-1)/3) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/3) [false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 787)^((787-1)/131) ≠ 1 :=
      @power_ne_one 787 2 ((787-1)/131) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime131,h131,True.intro⟩

theorem prime797 : Nat.Prime 797 := by
  apply prime_of_checked 797 2 [2,2,199] (by decide +kernel)
  · exact @power_one 797 2 (797-1) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 797)^((797-1)/2) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/2) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 797)^((797-1)/199) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/199) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime199,h199,True.intro⟩

theorem prime821 : Nat.Prime 821 := by
  apply prime_of_checked 821 2 [2,2,5,41] (by decide +kernel)
  · exact @power_one 821 2 (821-1) [false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 821)^((821-1)/2) ≠ 1 :=
      @power_ne_one 821 2 ((821-1)/2) [false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 821)^((821-1)/5) ≠ 1 :=
      @power_ne_one 821 2 ((821-1)/5) [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 821)^((821-1)/41) ≠ 1 :=
      @power_ne_one 821 2 ((821-1)/41) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime41,h41,True.intro⟩

theorem prime829 : Nat.Prime 829 := by
  apply prime_of_checked 829 2 [2,2,3,3,23] (by decide +kernel)
  · exact @power_one 829 2 (829-1) [false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 829)^((829-1)/2) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/2) [false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 829)^((829-1)/3) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/3) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 829)^((829-1)/23) ≠ 1 :=
      @power_ne_one 829 2 ((829-1)/23) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime23,h23,True.intro⟩

theorem prime863 : Nat.Prime 863 := by
  apply prime_of_checked 863 5 [2,431] (by decide +kernel)
  · exact @power_one 863 5 (863-1) [false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 863)^((863-1)/2) ≠ 1 :=
      @power_ne_one 863 5 ((863-1)/2) [true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (5 : ZMod 863)^((863-1)/431) ≠ 1 :=
      @power_ne_one 863 5 ((863-1)/431) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime431,h431,True.intro⟩

theorem prime881 : Nat.Prime 881 := by
  apply prime_of_checked 881 3 [2,2,2,2,5,11] (by decide +kernel)
  · exact @power_one 881 3 (881-1) [false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 881)^((881-1)/2) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/2) [false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 881)^((881-1)/5) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/5) [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 881)^((881-1)/11) ≠ 1 :=
      @power_ne_one 881 3 ((881-1)/11) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,True.intro⟩

theorem prime883 : Nat.Prime 883 := by
  apply prime_of_checked 883 2 [2,3,3,7,7] (by decide +kernel)
  · exact @power_one 883 2 (883-1) [false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 883)^((883-1)/2) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/2) [true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 883)^((883-1)/3) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/3) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 883)^((883-1)/7) ≠ 1 :=
      @power_ne_one 883 2 ((883-1)/7) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,True.intro⟩

theorem prime887 : Nat.Prime 887 := by
  apply prime_of_checked 887 5 [2,443] (by decide +kernel)
  · exact @power_one 887 5 (887-1) [false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 887)^((887-1)/2) ≠ 1 :=
      @power_ne_one 887 5 ((887-1)/2) [true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (5 : ZMod 887)^((887-1)/443) ≠ 1 :=
      @power_ne_one 887 5 ((887-1)/443) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime443,h443,True.intro⟩

theorem prime911 : Nat.Prime 911 := by
  apply prime_of_checked 911 17 [2,5,7,13] (by decide +kernel)
  · exact @power_one 911 17 (911-1) [false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 911)^((911-1)/2) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/2) [true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 911)^((911-1)/5) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/5) [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 911)^((911-1)/7) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/7) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 911)^((911-1)/13) ≠ 1 :=
      @power_ne_one 911 17 ((911-1)/13) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime13,h13,True.intro⟩

theorem prime919 : Nat.Prime 919 := by
  apply prime_of_checked 919 7 [2,3,3,3,17] (by decide +kernel)
  · exact @power_one 919 7 (919-1) [false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 919)^((919-1)/2) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/2) [true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 919)^((919-1)/3) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/3) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 919)^((919-1)/17) ≠ 1 :=
      @power_ne_one 919 7 ((919-1)/17) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

theorem prime937 : Nat.Prime 937 := by
  apply prime_of_checked 937 5 [2,2,2,3,3,13] (by decide +kernel)
  · exact @power_one 937 5 (937-1) [false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 937)^((937-1)/2) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/2) [false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 937)^((937-1)/3) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/3) [false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 937)^((937-1)/13) ≠ 1 :=
      @power_ne_one 937 5 ((937-1)/13) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime13,h13,True.intro⟩

theorem prime941 : Nat.Prime 941 := by
  apply prime_of_checked 941 2 [2,2,5,47] (by decide +kernel)
  · exact @power_one 941 2 (941-1) [false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 941)^((941-1)/2) ≠ 1 :=
      @power_ne_one 941 2 ((941-1)/2) [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 941)^((941-1)/5) ≠ 1 :=
      @power_ne_one 941 2 ((941-1)/5) [false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 941)^((941-1)/47) ≠ 1 :=
      @power_ne_one 941 2 ((941-1)/47) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime47,h47,True.intro⟩

theorem prime977 : Nat.Prime 977 := by
  apply prime_of_checked 977 3 [2,2,2,2,61] (by decide +kernel)
  · exact @power_one 977 3 (977-1) [false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 977)^((977-1)/2) ≠ 1 :=
      @power_ne_one 977 3 ((977-1)/2) [false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 977)^((977-1)/61) ≠ 1 :=
      @power_ne_one 977 3 ((977-1)/61) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime61,h61,True.intro⟩

theorem prime983 : Nat.Prime 983 := by
  apply prime_of_checked 983 5 [2,491] (by decide +kernel)
  · exact @power_one 983 5 (983-1) [false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 983)^((983-1)/2) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/2) [true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (5 : ZMod 983)^((983-1)/491) ≠ 1 :=
      @power_ne_one 983 5 ((983-1)/491) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime491,h491,True.intro⟩

theorem prime1009 : Nat.Prime 1009 := by
  apply prime_of_checked 1009 11 [2,2,2,2,3,3,7] (by decide +kernel)
  · exact @power_one 1009 11 (1009-1) [false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1009)^((1009-1)/2) ≠ 1 :=
      @power_ne_one 1009 11 ((1009-1)/2) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1009)^((1009-1)/3) ≠ 1 :=
      @power_ne_one 1009 11 ((1009-1)/3) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 1009)^((1009-1)/7) ≠ 1 :=
      @power_ne_one 1009 11 ((1009-1)/7) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

theorem prime1049 : Nat.Prime 1049 := by
  apply prime_of_checked 1049 3 [2,2,2,131] (by decide +kernel)
  · exact @power_one 1049 3 (1049-1) [false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1049)^((1049-1)/2) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/2) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 1049)^((1049-1)/131) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/131) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime131,h131,True.intro⟩

theorem prime1061 : Nat.Prime 1061 := by
  apply prime_of_checked 1061 2 [2,2,5,53] (by decide +kernel)
  · exact @power_one 1061 2 (1061-1) [false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1061)^((1061-1)/2) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/2) [false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1061)^((1061-1)/5) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/5) [false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 1061)^((1061-1)/53) ≠ 1 :=
      @power_ne_one 1061 2 ((1061-1)/53) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime53,h53,True.intro⟩

theorem prime1109 : Nat.Prime 1109 := by
  apply prime_of_checked 1109 2 [2,2,277] (by decide +kernel)
  · exact @power_one 1109 2 (1109-1) [false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1109)^((1109-1)/2) ≠ 1 :=
      @power_ne_one 1109 2 ((1109-1)/2) [false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (2 : ZMod 1109)^((1109-1)/277) ≠ 1 :=
      @power_ne_one 1109 2 ((1109-1)/277) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime277,h277,True.intro⟩

end A154258.ThreePrime649529
