import Mathlib
import ThreePrime428339C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime569 : Nat.Prime 569 := by
  apply prime_of_checked 569 3 [2,2,2,71] (by decide +kernel)
  · exact @power_one 569 3 (569-1) [false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 569)^((569-1)/2) ≠ 1 :=
      @power_ne_one 569 3 ((569-1)/2) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 569)^((569-1)/71) ≠ 1 :=
      @power_ne_one 569 3 ((569-1)/71) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime71,h71,True.intro⟩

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

theorem prime593 : Nat.Prime 593 := by
  apply prime_of_checked 593 3 [2,2,2,2,37] (by decide +kernel)
  · exact @power_one 593 3 (593-1) [false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 593)^((593-1)/2) ≠ 1 :=
      @power_ne_one 593 3 ((593-1)/2) [false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 593)^((593-1)/37) ≠ 1 :=
      @power_ne_one 593 3 ((593-1)/37) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime37,h37,True.intro⟩

theorem prime601 : Nat.Prime 601 := by
  apply prime_of_checked 601 7 [2,2,2,3,5,5] (by decide +kernel)
  · exact @power_one 601 7 (601-1) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 601)^((601-1)/2) ≠ 1 :=
      @power_ne_one 601 7 ((601-1)/2) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 601)^((601-1)/3) ≠ 1 :=
      @power_ne_one 601 7 ((601-1)/3) [false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 601)^((601-1)/5) ≠ 1 :=
      @power_ne_one 601 7 ((601-1)/5) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,True.intro⟩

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

theorem prime641 : Nat.Prime 641 := by
  apply prime_of_checked 641 3 [2,2,2,2,2,2,2,5] (by decide +kernel)
  · exact @power_one 641 3 (641-1) [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 641)^((641-1)/2) ≠ 1 :=
      @power_ne_one 641 3 ((641-1)/2) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 641)^((641-1)/5) ≠ 1 :=
      @power_ne_one 641 3 ((641-1)/5) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,True.intro⟩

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

theorem prime653 : Nat.Prime 653 := by
  apply prime_of_checked 653 2 [2,2,163] (by decide +kernel)
  · exact @power_one 653 2 (653-1) [false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 653)^((653-1)/2) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/2) [false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 653)^((653-1)/163) ≠ 1 :=
      @power_ne_one 653 2 ((653-1)/163) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime163,h163,True.intro⟩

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

theorem prime727 : Nat.Prime 727 := by
  apply prime_of_checked 727 5 [2,3,11,11] (by decide +kernel)
  · exact @power_one 727 5 (727-1) [false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 727)^((727-1)/2) ≠ 1 :=
      @power_ne_one 727 5 ((727-1)/2) [true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 727)^((727-1)/3) ≠ 1 :=
      @power_ne_one 727 5 ((727-1)/3) [false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 727)^((727-1)/11) ≠ 1 :=
      @power_ne_one 727 5 ((727-1)/11) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime11,h11,True.intro⟩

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

theorem prime751 : Nat.Prime 751 := by
  apply prime_of_checked 751 3 [2,3,5,5,5] (by decide +kernel)
  · exact @power_one 751 3 (751-1) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 751)^((751-1)/2) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/2) [true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 751)^((751-1)/3) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/3) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 751)^((751-1)/5) ≠ 1 :=
      @power_ne_one 751 3 ((751-1)/5) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,True.intro⟩

theorem prime769 : Nat.Prime 769 := by
  apply prime_of_checked 769 11 [2,2,2,2,2,2,2,2,3] (by decide +kernel)
  · exact @power_one 769 11 (769-1) [false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 769)^((769-1)/2) ≠ 1 :=
      @power_ne_one 769 11 ((769-1)/2) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 769)^((769-1)/3) ≠ 1 :=
      @power_ne_one 769 11 ((769-1)/3) [false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,True.intro⟩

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

theorem prime827 : Nat.Prime 827 := by
  apply prime_of_checked 827 2 [2,7,59] (by decide +kernel)
  · exact @power_one 827 2 (827-1) [false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 827)^((827-1)/2) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/2) [true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 827)^((827-1)/7) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/7) [false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 827)^((827-1)/59) ≠ 1 :=
      @power_ne_one 827 2 ((827-1)/59) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime59,h59,True.intro⟩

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

theorem prime857 : Nat.Prime 857 := by
  apply prime_of_checked 857 3 [2,2,2,107] (by decide +kernel)
  · exact @power_one 857 3 (857-1) [false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 857)^((857-1)/2) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/2) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 857)^((857-1)/107) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/107) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,True.intro⟩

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

theorem prime971 : Nat.Prime 971 := by
  apply prime_of_checked 971 6 [2,5,97] (by decide +kernel)
  · exact @power_one 971 6 (971-1) [false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 971)^((971-1)/2) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/2) [true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 971)^((971-1)/5) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/5) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (6 : ZMod 971)^((971-1)/97) ≠ 1 :=
      @power_ne_one 971 6 ((971-1)/97) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime97,h97,True.intro⟩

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

theorem prime1013 : Nat.Prime 1013 := by
  apply prime_of_checked 1013 3 [2,2,11,23] (by decide +kernel)
  · exact @power_one 1013 3 (1013-1) [false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1013)^((1013-1)/2) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/2) [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1013)^((1013-1)/11) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/11) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 1013)^((1013-1)/23) ≠ 1 :=
      @power_ne_one 1013 3 ((1013-1)/23) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime23,h23,True.intro⟩

theorem prime1019 : Nat.Prime 1019 := by
  apply prime_of_checked 1019 2 [2,509] (by decide +kernel)
  · exact @power_one 1019 2 (1019-1) [false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1019)^((1019-1)/2) ≠ 1 :=
      @power_ne_one 1019 2 ((1019-1)/2) [true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h509 : (2 : ZMod 1019)^((1019-1)/509) ≠ 1 :=
      @power_ne_one 1019 2 ((1019-1)/509) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime509,h509,True.intro⟩

theorem prime1021 : Nat.Prime 1021 := by
  apply prime_of_checked 1021 10 [2,2,3,5,17] (by decide +kernel)
  · exact @power_one 1021 10 (1021-1) [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1021)^((1021-1)/2) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/2) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1021)^((1021-1)/3) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/3) [false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 1021)^((1021-1)/5) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/5) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 1021)^((1021-1)/17) ≠ 1 :=
      @power_ne_one 1021 10 ((1021-1)/17) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime17,h17,True.intro⟩

theorem prime1051 : Nat.Prime 1051 := by
  apply prime_of_checked 1051 7 [2,3,5,5,7] (by decide +kernel)
  · exact @power_one 1051 7 (1051-1) [false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1051)^((1051-1)/2) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/2) [true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1051)^((1051-1)/3) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/3) [false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1051)^((1051-1)/5) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/5) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 1051)^((1051-1)/7) ≠ 1 :=
      @power_ne_one 1051 7 ((1051-1)/7) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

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

theorem prime1063 : Nat.Prime 1063 := by
  apply prime_of_checked 1063 3 [2,3,3,59] (by decide +kernel)
  · exact @power_one 1063 3 (1063-1) [false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1063)^((1063-1)/2) ≠ 1 :=
      @power_ne_one 1063 3 ((1063-1)/2) [true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1063)^((1063-1)/3) ≠ 1 :=
      @power_ne_one 1063 3 ((1063-1)/3) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 1063)^((1063-1)/59) ≠ 1 :=
      @power_ne_one 1063 3 ((1063-1)/59) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime59,h59,True.intro⟩

theorem prime1087 : Nat.Prime 1087 := by
  apply prime_of_checked 1087 3 [2,3,181] (by decide +kernel)
  · exact @power_one 1087 3 (1087-1) [false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1087)^((1087-1)/2) ≠ 1 :=
      @power_ne_one 1087 3 ((1087-1)/2) [true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1087)^((1087-1)/3) ≠ 1 :=
      @power_ne_one 1087 3 ((1087-1)/3) [false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 1087)^((1087-1)/181) ≠ 1 :=
      @power_ne_one 1087 3 ((1087-1)/181) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime181,h181,True.intro⟩

theorem prime1091 : Nat.Prime 1091 := by
  apply prime_of_checked 1091 2 [2,5,109] (by decide +kernel)
  · exact @power_one 1091 2 (1091-1) [false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1091)^((1091-1)/2) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/2) [true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1091)^((1091-1)/5) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/5) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 1091)^((1091-1)/109) ≠ 1 :=
      @power_ne_one 1091 2 ((1091-1)/109) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime109,h109,True.intro⟩

theorem prime1097 : Nat.Prime 1097 := by
  apply prime_of_checked 1097 3 [2,2,2,137] (by decide +kernel)
  · exact @power_one 1097 3 (1097-1) [false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1097)^((1097-1)/2) ≠ 1 :=
      @power_ne_one 1097 3 ((1097-1)/2) [false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 1097)^((1097-1)/137) ≠ 1 :=
      @power_ne_one 1097 3 ((1097-1)/137) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime137,h137,True.intro⟩

theorem prime1129 : Nat.Prime 1129 := by
  apply prime_of_checked 1129 11 [2,2,2,3,47] (by decide +kernel)
  · exact @power_one 1129 11 (1129-1) [false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1129)^((1129-1)/2) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/2) [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1129)^((1129-1)/3) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/3) [false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (11 : ZMod 1129)^((1129-1)/47) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/47) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime47,h47,True.intro⟩

theorem prime1151 : Nat.Prime 1151 := by
  apply prime_of_checked 1151 17 [2,5,5,23] (by decide +kernel)
  · exact @power_one 1151 17 (1151-1) [false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 1151)^((1151-1)/2) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/2) [true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 1151)^((1151-1)/5) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/5) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (17 : ZMod 1151)^((1151-1)/23) ≠ 1 :=
      @power_ne_one 1151 17 ((1151-1)/23) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime23,h23,True.intro⟩

theorem prime1217 : Nat.Prime 1217 := by
  apply prime_of_checked 1217 3 [2,2,2,2,2,2,19] (by decide +kernel)
  · exact @power_one 1217 3 (1217-1) [false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1217)^((1217-1)/2) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/2) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1217)^((1217-1)/19) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/19) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime19,h19,True.intro⟩

end A154258.ThreePrime428339
