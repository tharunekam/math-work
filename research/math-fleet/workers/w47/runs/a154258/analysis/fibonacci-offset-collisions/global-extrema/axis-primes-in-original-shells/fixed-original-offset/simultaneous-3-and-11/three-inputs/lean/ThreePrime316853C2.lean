import Mathlib
import ThreePrime316853C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime503 : Nat.Prime 503 := by
  apply prime_of_checked 503 5 [2,251] (by decide +kernel)
  · exact @power_one 503 5 (503-1) [false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 503)^((503-1)/2) ≠ 1 :=
      @power_ne_one 503 5 ((503-1)/2) [true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (5 : ZMod 503)^((503-1)/251) ≠ 1 :=
      @power_ne_one 503 5 ((503-1)/251) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime251,h251,True.intro⟩

theorem prime521 : Nat.Prime 521 := by
  apply prime_of_checked 521 3 [2,2,2,5,13] (by decide +kernel)
  · exact @power_one 521 3 (521-1) [false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 521)^((521-1)/2) ≠ 1 :=
      @power_ne_one 521 3 ((521-1)/2) [false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 521)^((521-1)/5) ≠ 1 :=
      @power_ne_one 521 3 ((521-1)/5) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 521)^((521-1)/13) ≠ 1 :=
      @power_ne_one 521 3 ((521-1)/13) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime13,h13,True.intro⟩

theorem prime563 : Nat.Prime 563 := by
  apply prime_of_checked 563 2 [2,281] (by decide +kernel)
  · exact @power_one 563 2 (563-1) [false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 563)^((563-1)/2) ≠ 1 :=
      @power_ne_one 563 2 ((563-1)/2) [true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 563)^((563-1)/281) ≠ 1 :=
      @power_ne_one 563 2 ((563-1)/281) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime281,h281,True.intro⟩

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

theorem prime607 : Nat.Prime 607 := by
  apply prime_of_checked 607 3 [2,3,101] (by decide +kernel)
  · exact @power_one 607 3 (607-1) [false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 607)^((607-1)/2) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/2) [true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 607)^((607-1)/3) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/3) [false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 607)^((607-1)/101) ≠ 1 :=
      @power_ne_one 607 3 ((607-1)/101) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime101,h101,True.intro⟩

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

theorem prime719 : Nat.Prime 719 := by
  apply prime_of_checked 719 11 [2,359] (by decide +kernel)
  · exact @power_one 719 11 (719-1) [false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 719)^((719-1)/2) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/2) [true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (11 : ZMod 719)^((719-1)/359) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/359) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime359,h359,True.intro⟩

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

theorem prime743 : Nat.Prime 743 := by
  apply prime_of_checked 743 5 [2,7,53] (by decide +kernel)
  · exact @power_one 743 5 (743-1) [false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 743)^((743-1)/2) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/2) [true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 743)^((743-1)/7) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/7) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 743)^((743-1)/53) ≠ 1 :=
      @power_ne_one 743 5 ((743-1)/53) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime53,h53,True.intro⟩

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

theorem prime797 : Nat.Prime 797 := by
  apply prime_of_checked 797 2 [2,2,199] (by decide +kernel)
  · exact @power_one 797 2 (797-1) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 797)^((797-1)/2) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/2) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 797)^((797-1)/199) ≠ 1 :=
      @power_ne_one 797 2 ((797-1)/199) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime199,h199,True.intro⟩

theorem prime809 : Nat.Prime 809 := by
  apply prime_of_checked 809 3 [2,2,2,101] (by decide +kernel)
  · exact @power_one 809 3 (809-1) [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 809)^((809-1)/2) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/2) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 809)^((809-1)/101) ≠ 1 :=
      @power_ne_one 809 3 ((809-1)/101) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime101,h101,True.intro⟩

theorem prime811 : Nat.Prime 811 := by
  apply prime_of_checked 811 3 [2,3,3,3,3,5] (by decide +kernel)
  · exact @power_one 811 3 (811-1) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 811)^((811-1)/2) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/2) [true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 811)^((811-1)/3) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/3) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 811)^((811-1)/5) ≠ 1 :=
      @power_ne_one 811 3 ((811-1)/5) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime859 : Nat.Prime 859 := by
  apply prime_of_checked 859 2 [2,3,11,13] (by decide +kernel)
  · exact @power_one 859 2 (859-1) [false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 859)^((859-1)/2) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/2) [true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 859)^((859-1)/3) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/3) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 859)^((859-1)/11) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/11) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 859)^((859-1)/13) ≠ 1 :=
      @power_ne_one 859 2 ((859-1)/13) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime13,h13,True.intro⟩

theorem prime877 : Nat.Prime 877 := by
  apply prime_of_checked 877 2 [2,2,3,73] (by decide +kernel)
  · exact @power_one 877 2 (877-1) [false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 877)^((877-1)/2) ≠ 1 :=
      @power_ne_one 877 2 ((877-1)/2) [false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 877)^((877-1)/3) ≠ 1 :=
      @power_ne_one 877 2 ((877-1)/3) [false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 877)^((877-1)/73) ≠ 1 :=
      @power_ne_one 877 2 ((877-1)/73) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime73,h73,True.intro⟩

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

theorem prime947 : Nat.Prime 947 := by
  apply prime_of_checked 947 2 [2,11,43] (by decide +kernel)
  · exact @power_one 947 2 (947-1) [false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 947)^((947-1)/2) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/2) [true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 947)^((947-1)/11) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/11) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 947)^((947-1)/43) ≠ 1 :=
      @power_ne_one 947 2 ((947-1)/43) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime43,h43,True.intro⟩

theorem prime967 : Nat.Prime 967 := by
  apply prime_of_checked 967 5 [2,3,7,23] (by decide +kernel)
  · exact @power_one 967 5 (967-1) [false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 967)^((967-1)/2) ≠ 1 :=
      @power_ne_one 967 5 ((967-1)/2) [true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 967)^((967-1)/3) ≠ 1 :=
      @power_ne_one 967 5 ((967-1)/3) [false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 967)^((967-1)/7) ≠ 1 :=
      @power_ne_one 967 5 ((967-1)/7) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 967)^((967-1)/23) ≠ 1 :=
      @power_ne_one 967 5 ((967-1)/23) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,True.intro⟩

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

theorem prime1031 : Nat.Prime 1031 := by
  apply prime_of_checked 1031 14 [2,5,103] (by decide +kernel)
  · exact @power_one 1031 14 (1031-1) [false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 1031)^((1031-1)/2) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/2) [true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 1031)^((1031-1)/5) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/5) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (14 : ZMod 1031)^((1031-1)/103) ≠ 1 :=
      @power_ne_one 1031 14 ((1031-1)/103) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime103,h103,True.intro⟩

theorem prime1033 : Nat.Prime 1033 := by
  apply prime_of_checked 1033 5 [2,2,2,3,43] (by decide +kernel)
  · exact @power_one 1033 5 (1033-1) [false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1033)^((1033-1)/2) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/2) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1033)^((1033-1)/3) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/3) [false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 1033)^((1033-1)/43) ≠ 1 :=
      @power_ne_one 1033 5 ((1033-1)/43) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime43,h43,True.intro⟩

theorem prime1039 : Nat.Prime 1039 := by
  apply prime_of_checked 1039 3 [2,3,173] (by decide +kernel)
  · exact @power_one 1039 3 (1039-1) [false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1039)^((1039-1)/2) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/2) [true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1039)^((1039-1)/3) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/3) [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (3 : ZMod 1039)^((1039-1)/173) ≠ 1 :=
      @power_ne_one 1039 3 ((1039-1)/173) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime173,h173,True.intro⟩

theorem prime1049 : Nat.Prime 1049 := by
  apply prime_of_checked 1049 3 [2,2,2,131] (by decide +kernel)
  · exact @power_one 1049 3 (1049-1) [false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1049)^((1049-1)/2) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/2) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 1049)^((1049-1)/131) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/131) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime131,h131,True.intro⟩

theorem prime1069 : Nat.Prime 1069 := by
  apply prime_of_checked 1069 6 [2,2,3,89] (by decide +kernel)
  · exact @power_one 1069 6 (1069-1) [false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1069)^((1069-1)/2) ≠ 1 :=
      @power_ne_one 1069 6 ((1069-1)/2) [false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1069)^((1069-1)/3) ≠ 1 :=
      @power_ne_one 1069 6 ((1069-1)/3) [false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (6 : ZMod 1069)^((1069-1)/89) ≠ 1 :=
      @power_ne_one 1069 6 ((1069-1)/89) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime89,h89,True.intro⟩

theorem prime1103 : Nat.Prime 1103 := by
  apply prime_of_checked 1103 5 [2,19,29] (by decide +kernel)
  · exact @power_one 1103 5 (1103-1) [false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1103)^((1103-1)/2) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/2) [true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 1103)^((1103-1)/19) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/19) [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 1103)^((1103-1)/29) ≠ 1 :=
      @power_ne_one 1103 5 ((1103-1)/29) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime29,h29,True.intro⟩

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

theorem prime1193 : Nat.Prime 1193 := by
  apply prime_of_checked 1193 3 [2,2,2,149] (by decide +kernel)
  · exact @power_one 1193 3 (1193-1) [false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1193)^((1193-1)/2) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/2) [false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 1193)^((1193-1)/149) ≠ 1 :=
      @power_ne_one 1193 3 ((1193-1)/149) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime149,h149,True.intro⟩

theorem prime1201 : Nat.Prime 1201 := by
  apply prime_of_checked 1201 11 [2,2,2,2,3,5,5] (by decide +kernel)
  · exact @power_one 1201 11 (1201-1) [false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1201)^((1201-1)/2) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/2) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1201)^((1201-1)/3) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/3) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1201)^((1201-1)/5) ≠ 1 :=
      @power_ne_one 1201 11 ((1201-1)/5) [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,True.intro⟩

theorem prime1291 : Nat.Prime 1291 := by
  apply prime_of_checked 1291 2 [2,3,5,43] (by decide +kernel)
  · exact @power_one 1291 2 (1291-1) [false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1291)^((1291-1)/2) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/2) [true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1291)^((1291-1)/3) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/3) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1291)^((1291-1)/5) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/5) [false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1291)^((1291-1)/43) ≠ 1 :=
      @power_ne_one 1291 2 ((1291-1)/43) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime43,h43,True.intro⟩

theorem prime1301 : Nat.Prime 1301 := by
  apply prime_of_checked 1301 2 [2,2,5,5,13] (by decide +kernel)
  · exact @power_one 1301 2 (1301-1) [false,false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1301)^((1301-1)/2) ≠ 1 :=
      @power_ne_one 1301 2 ((1301-1)/2) [false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1301)^((1301-1)/5) ≠ 1 :=
      @power_ne_one 1301 2 ((1301-1)/5) [false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1301)^((1301-1)/13) ≠ 1 :=
      @power_ne_one 1301 2 ((1301-1)/13) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime13,h13,True.intro⟩

theorem prime1319 : Nat.Prime 1319 := by
  apply prime_of_checked 1319 13 [2,659] (by decide +kernel)
  · exact @power_one 1319 13 (1319-1) [false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1319)^((1319-1)/2) ≠ 1 :=
      @power_ne_one 1319 13 ((1319-1)/2) [true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h659 : (13 : ZMod 1319)^((1319-1)/659) ≠ 1 :=
      @power_ne_one 1319 13 ((1319-1)/659) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime659,h659,True.intro⟩

theorem prime1361 : Nat.Prime 1361 := by
  apply prime_of_checked 1361 3 [2,2,2,2,5,17] (by decide +kernel)
  · exact @power_one 1361 3 (1361-1) [false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1361)^((1361-1)/2) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/2) [false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1361)^((1361-1)/5) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/5) [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 1361)^((1361-1)/17) ≠ 1 :=
      @power_ne_one 1361 3 ((1361-1)/17) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime17,h17,True.intro⟩

end A154258.ThreePrime316853
