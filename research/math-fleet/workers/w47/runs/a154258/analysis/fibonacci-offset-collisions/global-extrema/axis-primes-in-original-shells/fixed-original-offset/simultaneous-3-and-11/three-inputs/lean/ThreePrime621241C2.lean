import Mathlib
import ThreePrime621241C1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime569 : Nat.Prime 569 := by
  apply prime_of_checked 569 3 [2,2,2,71] (by decide +kernel)
  · exact @power_one 569 3 (569-1) [false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 569)^((569-1)/2) ≠ 1 :=
      @power_ne_one 569 3 ((569-1)/2) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 569)^((569-1)/71) ≠ 1 :=
      @power_ne_one 569 3 ((569-1)/71) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime71,h71,True.intro⟩

theorem prime587 : Nat.Prime 587 := by
  apply prime_of_checked 587 2 [2,293] (by decide +kernel)
  · exact @power_one 587 2 (587-1) [false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 587)^((587-1)/2) ≠ 1 :=
      @power_ne_one 587 2 ((587-1)/2) [true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 587)^((587-1)/293) ≠ 1 :=
      @power_ne_one 587 2 ((587-1)/293) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime293,h293,True.intro⟩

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

theorem prime631 : Nat.Prime 631 := by
  apply prime_of_checked 631 3 [2,3,3,5,7] (by decide +kernel)
  · exact @power_one 631 3 (631-1) [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 631)^((631-1)/2) ≠ 1 :=
      @power_ne_one 631 3 ((631-1)/2) [true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 631)^((631-1)/3) ≠ 1 :=
      @power_ne_one 631 3 ((631-1)/3) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 631)^((631-1)/5) ≠ 1 :=
      @power_ne_one 631 3 ((631-1)/5) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 631)^((631-1)/7) ≠ 1 :=
      @power_ne_one 631 3 ((631-1)/7) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,True.intro⟩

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

theorem prime719 : Nat.Prime 719 := by
  apply prime_of_checked 719 11 [2,359] (by decide +kernel)
  · exact @power_one 719 11 (719-1) [false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 719)^((719-1)/2) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/2) [true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (11 : ZMod 719)^((719-1)/359) ≠ 1 :=
      @power_ne_one 719 11 ((719-1)/359) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime359,h359,True.intro⟩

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

theorem prime823 : Nat.Prime 823 := by
  apply prime_of_checked 823 3 [2,3,137] (by decide +kernel)
  · exact @power_one 823 3 (823-1) [false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 823)^((823-1)/2) ≠ 1 :=
      @power_ne_one 823 3 ((823-1)/2) [true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 823)^((823-1)/3) ≠ 1 :=
      @power_ne_one 823 3 ((823-1)/3) [false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 823)^((823-1)/137) ≠ 1 :=
      @power_ne_one 823 3 ((823-1)/137) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime137,h137,True.intro⟩

theorem prime853 : Nat.Prime 853 := by
  apply prime_of_checked 853 2 [2,2,3,71] (by decide +kernel)
  · exact @power_one 853 2 (853-1) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 853)^((853-1)/2) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/2) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 853)^((853-1)/3) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/3) [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 853)^((853-1)/71) ≠ 1 :=
      @power_ne_one 853 2 ((853-1)/71) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime71,h71,True.intro⟩

theorem prime857 : Nat.Prime 857 := by
  apply prime_of_checked 857 3 [2,2,2,107] (by decide +kernel)
  · exact @power_one 857 3 (857-1) [false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 857)^((857-1)/2) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/2) [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 857)^((857-1)/107) ≠ 1 :=
      @power_ne_one 857 3 ((857-1)/107) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,True.intro⟩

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

theorem prime929 : Nat.Prime 929 := by
  apply prime_of_checked 929 3 [2,2,2,2,2,29] (by decide +kernel)
  · exact @power_one 929 3 (929-1) [false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 929)^((929-1)/2) ≠ 1 :=
      @power_ne_one 929 3 ((929-1)/2) [false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 929)^((929-1)/29) ≠ 1 :=
      @power_ne_one 929 3 ((929-1)/29) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime29,h29,True.intro⟩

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

theorem prime953 : Nat.Prime 953 := by
  apply prime_of_checked 953 3 [2,2,2,7,17] (by decide +kernel)
  · exact @power_one 953 3 (953-1) [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 953)^((953-1)/2) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/2) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 953)^((953-1)/7) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/7) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 953)^((953-1)/17) ≠ 1 :=
      @power_ne_one 953 3 ((953-1)/17) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime17,h17,True.intro⟩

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

theorem prime1049 : Nat.Prime 1049 := by
  apply prime_of_checked 1049 3 [2,2,2,131] (by decide +kernel)
  · exact @power_one 1049 3 (1049-1) [false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1049)^((1049-1)/2) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/2) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 1049)^((1049-1)/131) ≠ 1 :=
      @power_ne_one 1049 3 ((1049-1)/131) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime131,h131,True.intro⟩

theorem prime1117 : Nat.Prime 1117 := by
  apply prime_of_checked 1117 2 [2,2,3,3,31] (by decide +kernel)
  · exact @power_one 1117 2 (1117-1) [false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1117)^((1117-1)/2) ≠ 1 :=
      @power_ne_one 1117 2 ((1117-1)/2) [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1117)^((1117-1)/3) ≠ 1 :=
      @power_ne_one 1117 2 ((1117-1)/3) [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 1117)^((1117-1)/31) ≠ 1 :=
      @power_ne_one 1117 2 ((1117-1)/31) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime31,h31,True.intro⟩

theorem prime1123 : Nat.Prime 1123 := by
  apply prime_of_checked 1123 2 [2,3,11,17] (by decide +kernel)
  · exact @power_one 1123 2 (1123-1) [false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1123)^((1123-1)/2) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/2) [true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1123)^((1123-1)/3) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/3) [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1123)^((1123-1)/11) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/11) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1123)^((1123-1)/17) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/17) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime17,h17,True.intro⟩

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

theorem prime1217 : Nat.Prime 1217 := by
  apply prime_of_checked 1217 3 [2,2,2,2,2,2,19] (by decide +kernel)
  · exact @power_one 1217 3 (1217-1) [false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1217)^((1217-1)/2) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/2) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 1217)^((1217-1)/19) ≠ 1 :=
      @power_ne_one 1217 3 ((1217-1)/19) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime19,h19,True.intro⟩

theorem prime1223 : Nat.Prime 1223 := by
  apply prime_of_checked 1223 5 [2,13,47] (by decide +kernel)
  · exact @power_one 1223 5 (1223-1) [false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1223)^((1223-1)/2) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/2) [true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1223)^((1223-1)/13) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/13) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 1223)^((1223-1)/47) ≠ 1 :=
      @power_ne_one 1223 5 ((1223-1)/47) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime47,h47,True.intro⟩

theorem prime1229 : Nat.Prime 1229 := by
  apply prime_of_checked 1229 2 [2,2,307] (by decide +kernel)
  · exact @power_one 1229 2 (1229-1) [false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1229)^((1229-1)/2) ≠ 1 :=
      @power_ne_one 1229 2 ((1229-1)/2) [false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 1229)^((1229-1)/307) ≠ 1 :=
      @power_ne_one 1229 2 ((1229-1)/307) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime307,h307,True.intro⟩

theorem prime1249 : Nat.Prime 1249 := by
  apply prime_of_checked 1249 7 [2,2,2,2,2,3,13] (by decide +kernel)
  · exact @power_one 1249 7 (1249-1) [false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1249)^((1249-1)/2) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/2) [false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1249)^((1249-1)/3) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/3) [false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 1249)^((1249-1)/13) ≠ 1 :=
      @power_ne_one 1249 7 ((1249-1)/13) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,True.intro⟩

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

theorem prime1399 : Nat.Prime 1399 := by
  apply prime_of_checked 1399 13 [2,3,233] (by decide +kernel)
  · exact @power_one 1399 13 (1399-1) [false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1399)^((1399-1)/2) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/2) [true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 1399)^((1399-1)/3) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/3) [false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (13 : ZMod 1399)^((1399-1)/233) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/233) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime233,h233,True.intro⟩

theorem prime1427 : Nat.Prime 1427 := by
  apply prime_of_checked 1427 2 [2,23,31] (by decide +kernel)
  · exact @power_one 1427 2 (1427-1) [false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1427)^((1427-1)/2) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/2) [true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1427)^((1427-1)/23) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/23) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 1427)^((1427-1)/31) ≠ 1 :=
      @power_ne_one 1427 2 ((1427-1)/31) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime31,h31,True.intro⟩

theorem prime1433 : Nat.Prime 1433 := by
  apply prime_of_checked 1433 3 [2,2,2,179] (by decide +kernel)
  · exact @power_one 1433 3 (1433-1) [false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1433)^((1433-1)/2) ≠ 1 :=
      @power_ne_one 1433 3 ((1433-1)/2) [false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 1433)^((1433-1)/179) ≠ 1 :=
      @power_ne_one 1433 3 ((1433-1)/179) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime179,h179,True.intro⟩

theorem prime1453 : Nat.Prime 1453 := by
  apply prime_of_checked 1453 2 [2,2,3,11,11] (by decide +kernel)
  · exact @power_one 1453 2 (1453-1) [false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1453)^((1453-1)/2) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/2) [false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1453)^((1453-1)/3) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/3) [false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1453)^((1453-1)/11) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/11) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime11,h11,True.intro⟩

theorem prime1483 : Nat.Prime 1483 := by
  apply prime_of_checked 1483 2 [2,3,13,19] (by decide +kernel)
  · exact @power_one 1483 2 (1483-1) [false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1483)^((1483-1)/2) ≠ 1 :=
      @power_ne_one 1483 2 ((1483-1)/2) [true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1483)^((1483-1)/3) ≠ 1 :=
      @power_ne_one 1483 2 ((1483-1)/3) [false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1483)^((1483-1)/13) ≠ 1 :=
      @power_ne_one 1483 2 ((1483-1)/13) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1483)^((1483-1)/19) ≠ 1 :=
      @power_ne_one 1483 2 ((1483-1)/19) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime19,h19,True.intro⟩

end A154258.ThreePrime621241
