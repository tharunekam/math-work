import Mathlib
import ThreePrime91079C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime5623 : Nat.Prime 5623 := by
  apply prime_of_checked 5623 5 [2,3,937] (by decide +kernel)
  · exact @power_one 5623 5 (5623-1) [false,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5623)^((5623-1)/2) ≠ 1 :=
      @power_ne_one 5623 5 ((5623-1)/2) [true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5623)^((5623-1)/3) ≠ 1 :=
      @power_ne_one 5623 5 ((5623-1)/3) [false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h937 : (5 : ZMod 5623)^((5623-1)/937) ≠ 1 :=
      @power_ne_one 5623 5 ((5623-1)/937) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime937,h937,True.intro⟩

theorem prime5879 : Nat.Prime 5879 := by
  apply prime_of_checked 5879 11 [2,2939] (by decide +kernel)
  · exact @power_one 5879 11 (5879-1) [false,true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5879)^((5879-1)/2) ≠ 1 :=
      @power_ne_one 5879 11 ((5879-1)/2) [true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2939 : (11 : ZMod 5879)^((5879-1)/2939) ≠ 1 :=
      @power_ne_one 5879 11 ((5879-1)/2939) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2939,h2939,True.intro⟩

theorem prime6299 : Nat.Prime 6299 := by
  apply prime_of_checked 6299 2 [2,47,67] (by decide +kernel)
  · exact @power_one 6299 2 (6299-1) [false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6299)^((6299-1)/2) ≠ 1 :=
      @power_ne_one 6299 2 ((6299-1)/2) [true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 6299)^((6299-1)/47) ≠ 1 :=
      @power_ne_one 6299 2 ((6299-1)/47) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 6299)^((6299-1)/67) ≠ 1 :=
      @power_ne_one 6299 2 ((6299-1)/67) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime67,h67,True.intro⟩

theorem prime6803 : Nat.Prime 6803 := by
  apply prime_of_checked 6803 2 [2,19,179] (by decide +kernel)
  · exact @power_one 6803 2 (6803-1) [false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6803)^((6803-1)/2) ≠ 1 :=
      @power_ne_one 6803 2 ((6803-1)/2) [true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 6803)^((6803-1)/19) ≠ 1 :=
      @power_ne_one 6803 2 ((6803-1)/19) [false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (2 : ZMod 6803)^((6803-1)/179) ≠ 1 :=
      @power_ne_one 6803 2 ((6803-1)/179) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime179,h179,True.intro⟩

theorem prime6899 : Nat.Prime 6899 := by
  apply prime_of_checked 6899 2 [2,3449] (by decide +kernel)
  · exact @power_one 6899 2 (6899-1) [false,true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6899)^((6899-1)/2) ≠ 1 :=
      @power_ne_one 6899 2 ((6899-1)/2) [true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3449 : (2 : ZMod 6899)^((6899-1)/3449) ≠ 1 :=
      @power_ne_one 6899 2 ((6899-1)/3449) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3449,h3449,True.intro⟩

theorem prime7159 : Nat.Prime 7159 := by
  apply prime_of_checked 7159 3 [2,3,1193] (by decide +kernel)
  · exact @power_one 7159 3 (7159-1) [false,true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7159)^((7159-1)/2) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/2) [true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 7159)^((7159-1)/3) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/3) [false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1193 : (3 : ZMod 7159)^((7159-1)/1193) ≠ 1 :=
      @power_ne_one 7159 3 ((7159-1)/1193) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1193,h1193,True.intro⟩

theorem prime7193 : Nat.Prime 7193 := by
  apply prime_of_checked 7193 3 [2,2,2,29,31] (by decide +kernel)
  · exact @power_one 7193 3 (7193-1) [false,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7193)^((7193-1)/2) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/2) [false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 7193)^((7193-1)/29) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/29) [false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 7193)^((7193-1)/31) ≠ 1 :=
      @power_ne_one 7193 3 ((7193-1)/31) [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime31,h31,True.intro⟩

theorem prime7547 : Nat.Prime 7547 := by
  apply prime_of_checked 7547 2 [2,7,7,7,11] (by decide +kernel)
  · exact @power_one 7547 2 (7547-1) [false,true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7547)^((7547-1)/2) ≠ 1 :=
      @power_ne_one 7547 2 ((7547-1)/2) [true,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7547)^((7547-1)/7) ≠ 1 :=
      @power_ne_one 7547 2 ((7547-1)/7) [false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 7547)^((7547-1)/11) ≠ 1 :=
      @power_ne_one 7547 2 ((7547-1)/11) [false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime7,h7,prime11,h11,True.intro⟩

theorem prime7717 : Nat.Prime 7717 := by
  apply prime_of_checked 7717 2 [2,2,3,643] (by decide +kernel)
  · exact @power_one 7717 2 (7717-1) [false,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7717)^((7717-1)/2) ≠ 1 :=
      @power_ne_one 7717 2 ((7717-1)/2) [false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 7717)^((7717-1)/3) ≠ 1 :=
      @power_ne_one 7717 2 ((7717-1)/3) [false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 7717)^((7717-1)/643) ≠ 1 :=
      @power_ne_one 7717 2 ((7717-1)/643) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime643,h643,True.intro⟩

theorem prime8269 : Nat.Prime 8269 := by
  apply prime_of_checked 8269 2 [2,2,3,13,53] (by decide +kernel)
  · exact @power_one 8269 2 (8269-1) [false,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8269)^((8269-1)/2) ≠ 1 :=
      @power_ne_one 8269 2 ((8269-1)/2) [false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8269)^((8269-1)/3) ≠ 1 :=
      @power_ne_one 8269 2 ((8269-1)/3) [false,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 8269)^((8269-1)/13) ≠ 1 :=
      @power_ne_one 8269 2 ((8269-1)/13) [false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 8269)^((8269-1)/53) ≠ 1 :=
      @power_ne_one 8269 2 ((8269-1)/53) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime53,h53,True.intro⟩

theorem prime8647 : Nat.Prime 8647 := by
  apply prime_of_checked 8647 3 [2,3,11,131] (by decide +kernel)
  · exact @power_one 8647 3 (8647-1) [false,true,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8647)^((8647-1)/2) ≠ 1 :=
      @power_ne_one 8647 3 ((8647-1)/2) [true,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 8647)^((8647-1)/3) ≠ 1 :=
      @power_ne_one 8647 3 ((8647-1)/3) [false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 8647)^((8647-1)/11) ≠ 1 :=
      @power_ne_one 8647 3 ((8647-1)/11) [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 8647)^((8647-1)/131) ≠ 1 :=
      @power_ne_one 8647 3 ((8647-1)/131) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime131,h131,True.intro⟩

theorem prime9521 : Nat.Prime 9521 := by
  apply prime_of_checked 9521 3 [2,2,2,2,5,7,17] (by decide +kernel)
  · exact @power_one 9521 3 (9521-1) [false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9521)^((9521-1)/2) ≠ 1 :=
      @power_ne_one 9521 3 ((9521-1)/2) [false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 9521)^((9521-1)/5) ≠ 1 :=
      @power_ne_one 9521 3 ((9521-1)/5) [false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 9521)^((9521-1)/7) ≠ 1 :=
      @power_ne_one 9521 3 ((9521-1)/7) [false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 9521)^((9521-1)/17) ≠ 1 :=
      @power_ne_one 9521 3 ((9521-1)/17) [false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime17,h17,True.intro⟩

theorem prime9601 : Nat.Prime 9601 := by
  apply prime_of_checked 9601 13 [2,2,2,2,2,2,2,3,5,5] (by decide +kernel)
  · exact @power_one 9601 13 (9601-1) [false,false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 9601)^((9601-1)/2) ≠ 1 :=
      @power_ne_one 9601 13 ((9601-1)/2) [false,false,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 9601)^((9601-1)/3) ≠ 1 :=
      @power_ne_one 9601 13 ((9601-1)/3) [false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 9601)^((9601-1)/5) ≠ 1 :=
      @power_ne_one 9601 13 ((9601-1)/5) [false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,True.intro⟩

theorem prime9749 : Nat.Prime 9749 := by
  apply prime_of_checked 9749 2 [2,2,2437] (by decide +kernel)
  · exact @power_one 9749 2 (9749-1) [false,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9749)^((9749-1)/2) ≠ 1 :=
      @power_ne_one 9749 2 ((9749-1)/2) [false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2437 : (2 : ZMod 9749)^((9749-1)/2437) ≠ 1 :=
      @power_ne_one 9749 2 ((9749-1)/2437) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2437,h2437,True.intro⟩

theorem prime9857 : Nat.Prime 9857 := by
  apply prime_of_checked 9857 5 [2,2,2,2,2,2,2,7,11] (by decide +kernel)
  · exact @power_one 9857 5 (9857-1) [false,false,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 9857)^((9857-1)/2) ≠ 1 :=
      @power_ne_one 9857 5 ((9857-1)/2) [false,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 9857)^((9857-1)/7) ≠ 1 :=
      @power_ne_one 9857 5 ((9857-1)/7) [false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 9857)^((9857-1)/11) ≠ 1 :=
      @power_ne_one 9857 5 ((9857-1)/11) [false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime11,h11,True.intro⟩

theorem prime9931 : Nat.Prime 9931 := by
  apply prime_of_checked 9931 10 [2,3,5,331] (by decide +kernel)
  · exact @power_one 9931 10 (9931-1) [false,true,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 9931)^((9931-1)/2) ≠ 1 :=
      @power_ne_one 9931 10 ((9931-1)/2) [true,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 9931)^((9931-1)/3) ≠ 1 :=
      @power_ne_one 9931 10 ((9931-1)/3) [false,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 9931)^((9931-1)/5) ≠ 1 :=
      @power_ne_one 9931 10 ((9931-1)/5) [false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h331 : (10 : ZMod 9931)^((9931-1)/331) ≠ 1 :=
      @power_ne_one 9931 10 ((9931-1)/331) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime331,h331,True.intro⟩

theorem prime10391 : Nat.Prime 10391 := by
  apply prime_of_checked 10391 19 [2,5,1039] (by decide +kernel)
  · exact @power_one 10391 19 (10391-1) [false,true,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 10391)^((10391-1)/2) ≠ 1 :=
      @power_ne_one 10391 19 ((10391-1)/2) [true,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 10391)^((10391-1)/5) ≠ 1 :=
      @power_ne_one 10391 19 ((10391-1)/5) [false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1039 : (19 : ZMod 10391)^((10391-1)/1039) ≠ 1 :=
      @power_ne_one 10391 19 ((10391-1)/1039) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1039,h1039,True.intro⟩

theorem prime11087 : Nat.Prime 11087 := by
  apply prime_of_checked 11087 5 [2,23,241] (by decide +kernel)
  · exact @power_one 11087 5 (11087-1) [false,true,true,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 11087)^((11087-1)/2) ≠ 1 :=
      @power_ne_one 11087 5 ((11087-1)/2) [true,true,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 11087)^((11087-1)/23) ≠ 1 :=
      @power_ne_one 11087 5 ((11087-1)/23) [false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h241 : (5 : ZMod 11087)^((11087-1)/241) ≠ 1 :=
      @power_ne_one 11087 5 ((11087-1)/241) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime241,h241,True.intro⟩

theorem prime11159 : Nat.Prime 11159 := by
  apply prime_of_checked 11159 7 [2,7,797] (by decide +kernel)
  · exact @power_one 11159 7 (11159-1) [false,true,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11159)^((11159-1)/2) ≠ 1 :=
      @power_ne_one 11159 7 ((11159-1)/2) [true,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 11159)^((11159-1)/7) ≠ 1 :=
      @power_ne_one 11159 7 ((11159-1)/7) [false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h797 : (7 : ZMod 11159)^((11159-1)/797) ≠ 1 :=
      @power_ne_one 11159 7 ((11159-1)/797) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime797,h797,True.intro⟩

theorem prime11549 : Nat.Prime 11549 := by
  apply prime_of_checked 11549 2 [2,2,2887] (by decide +kernel)
  · exact @power_one 11549 2 (11549-1) [false,false,true,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11549)^((11549-1)/2) ≠ 1 :=
      @power_ne_one 11549 2 ((11549-1)/2) [false,true,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2887 : (2 : ZMod 11549)^((11549-1)/2887) ≠ 1 :=
      @power_ne_one 11549 2 ((11549-1)/2887) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2887,h2887,True.intro⟩

theorem prime12011 : Nat.Prime 12011 := by
  apply prime_of_checked 12011 2 [2,5,1201] (by decide +kernel)
  · exact @power_one 12011 2 (12011-1) [false,true,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12011)^((12011-1)/2) ≠ 1 :=
      @power_ne_one 12011 2 ((12011-1)/2) [true,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12011)^((12011-1)/5) ≠ 1 :=
      @power_ne_one 12011 2 ((12011-1)/5) [false,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1201 : (2 : ZMod 12011)^((12011-1)/1201) ≠ 1 :=
      @power_ne_one 12011 2 ((12011-1)/1201) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1201,h1201,True.intro⟩

theorem prime12799 : Nat.Prime 12799 := by
  apply prime_of_checked 12799 13 [2,3,3,3,3,79] (by decide +kernel)
  · exact @power_one 12799 13 (12799-1) [false,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 12799)^((12799-1)/2) ≠ 1 :=
      @power_ne_one 12799 13 ((12799-1)/2) [true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 12799)^((12799-1)/3) ≠ 1 :=
      @power_ne_one 12799 13 ((12799-1)/3) [false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (13 : ZMod 12799)^((12799-1)/79) ≠ 1 :=
      @power_ne_one 12799 13 ((12799-1)/79) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime79,h79,True.intro⟩

theorem prime13159 : Nat.Prime 13159 := by
  apply prime_of_checked 13159 3 [2,3,3,17,43] (by decide +kernel)
  · exact @power_one 13159 3 (13159-1) [false,true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 13159)^((13159-1)/2) ≠ 1 :=
      @power_ne_one 13159 3 ((13159-1)/2) [true,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 13159)^((13159-1)/3) ≠ 1 :=
      @power_ne_one 13159 3 ((13159-1)/3) [false,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 13159)^((13159-1)/17) ≠ 1 :=
      @power_ne_one 13159 3 ((13159-1)/17) [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 13159)^((13159-1)/43) ≠ 1 :=
      @power_ne_one 13159 3 ((13159-1)/43) [false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime17,h17,prime43,h43,True.intro⟩

theorem prime13763 : Nat.Prime 13763 := by
  apply prime_of_checked 13763 2 [2,7,983] (by decide +kernel)
  · exact @power_one 13763 2 (13763-1) [false,true,false,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13763)^((13763-1)/2) ≠ 1 :=
      @power_ne_one 13763 2 ((13763-1)/2) [true,false,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 13763)^((13763-1)/7) ≠ 1 :=
      @power_ne_one 13763 2 ((13763-1)/7) [false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h983 : (2 : ZMod 13763)^((13763-1)/983) ≠ 1 :=
      @power_ne_one 13763 2 ((13763-1)/983) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime983,h983,True.intro⟩

theorem prime14251 : Nat.Prime 14251 := by
  apply prime_of_checked 14251 3 [2,3,5,5,5,19] (by decide +kernel)
  · exact @power_one 14251 3 (14251-1) [false,true,false,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 14251)^((14251-1)/2) ≠ 1 :=
      @power_ne_one 14251 3 ((14251-1)/2) [true,false,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 14251)^((14251-1)/3) ≠ 1 :=
      @power_ne_one 14251 3 ((14251-1)/3) [false,true,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 14251)^((14251-1)/5) ≠ 1 :=
      @power_ne_one 14251 3 ((14251-1)/5) [false,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 14251)^((14251-1)/19) ≠ 1 :=
      @power_ne_one 14251 3 ((14251-1)/19) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime19,h19,True.intro⟩

theorem prime14387 : Nat.Prime 14387 := by
  apply prime_of_checked 14387 2 [2,7193] (by decide +kernel)
  · exact @power_one 14387 2 (14387-1) [false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14387)^((14387-1)/2) ≠ 1 :=
      @power_ne_one 14387 2 ((14387-1)/2) [true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7193 : (2 : ZMod 14387)^((14387-1)/7193) ≠ 1 :=
      @power_ne_one 14387 2 ((14387-1)/7193) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7193,h7193,True.intro⟩

theorem prime15511 : Nat.Prime 15511 := by
  apply prime_of_checked 15511 3 [2,3,5,11,47] (by decide +kernel)
  · exact @power_one 15511 3 (15511-1) [false,true,true,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 15511)^((15511-1)/2) ≠ 1 :=
      @power_ne_one 15511 3 ((15511-1)/2) [true,true,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 15511)^((15511-1)/3) ≠ 1 :=
      @power_ne_one 15511 3 ((15511-1)/3) [false,true,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 15511)^((15511-1)/5) ≠ 1 :=
      @power_ne_one 15511 3 ((15511-1)/5) [false,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 15511)^((15511-1)/11) ≠ 1 :=
      @power_ne_one 15511 3 ((15511-1)/11) [false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 15511)^((15511-1)/47) ≠ 1 :=
      @power_ne_one 15511 3 ((15511-1)/47) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime47,h47,True.intro⟩

theorem prime15569 : Nat.Prime 15569 := by
  apply prime_of_checked 15569 3 [2,2,2,2,7,139] (by decide +kernel)
  · exact @power_one 15569 3 (15569-1) [false,false,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 15569)^((15569-1)/2) ≠ 1 :=
      @power_ne_one 15569 3 ((15569-1)/2) [false,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 15569)^((15569-1)/7) ≠ 1 :=
      @power_ne_one 15569 3 ((15569-1)/7) [false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 15569)^((15569-1)/139) ≠ 1 :=
      @power_ne_one 15569 3 ((15569-1)/139) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime139,h139,True.intro⟩

theorem prime16183 : Nat.Prime 16183 := by
  apply prime_of_checked 16183 3 [2,3,3,29,31] (by decide +kernel)
  · exact @power_one 16183 3 (16183-1) [false,true,true,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 16183)^((16183-1)/2) ≠ 1 :=
      @power_ne_one 16183 3 ((16183-1)/2) [true,true,false,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 16183)^((16183-1)/3) ≠ 1 :=
      @power_ne_one 16183 3 ((16183-1)/3) [false,true,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 16183)^((16183-1)/29) ≠ 1 :=
      @power_ne_one 16183 3 ((16183-1)/29) [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 16183)^((16183-1)/31) ≠ 1 :=
      @power_ne_one 16183 3 ((16183-1)/31) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime29,h29,prime31,h31,True.intro⟩

theorem prime18049 : Nat.Prime 18049 := by
  apply prime_of_checked 18049 13 [2,2,2,2,2,2,2,3,47] (by decide +kernel)
  · exact @power_one 18049 13 (18049-1) [false,false,false,false,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 18049)^((18049-1)/2) ≠ 1 :=
      @power_ne_one 18049 13 ((18049-1)/2) [false,false,false,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 18049)^((18049-1)/3) ≠ 1 :=
      @power_ne_one 18049 13 ((18049-1)/3) [false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (13 : ZMod 18049)^((18049-1)/47) ≠ 1 :=
      @power_ne_one 18049 13 ((18049-1)/47) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime47,h47,True.intro⟩

theorem prime20849 : Nat.Prime 20849 := by
  apply prime_of_checked 20849 3 [2,2,2,2,1303] (by decide +kernel)
  · exact @power_one 20849 3 (20849-1) [false,false,false,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20849)^((20849-1)/2) ≠ 1 :=
      @power_ne_one 20849 3 ((20849-1)/2) [false,false,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (3 : ZMod 20849)^((20849-1)/1303) ≠ 1 :=
      @power_ne_one 20849 3 ((20849-1)/1303) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime1303,h1303,True.intro⟩

theorem prime21011 : Nat.Prime 21011 := by
  apply prime_of_checked 21011 2 [2,5,11,191] (by decide +kernel)
  · exact @power_one 21011 2 (21011-1) [false,true,false,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21011)^((21011-1)/2) ≠ 1 :=
      @power_ne_one 21011 2 ((21011-1)/2) [true,false,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 21011)^((21011-1)/5) ≠ 1 :=
      @power_ne_one 21011 2 ((21011-1)/5) [false,true,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 21011)^((21011-1)/11) ≠ 1 :=
      @power_ne_one 21011 2 ((21011-1)/11) [false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 21011)^((21011-1)/191) ≠ 1 :=
      @power_ne_one 21011 2 ((21011-1)/191) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime191,h191,True.intro⟩

theorem prime22129 : Nat.Prime 22129 := by
  apply prime_of_checked 22129 19 [2,2,2,2,3,461] (by decide +kernel)
  · exact @power_one 22129 19 (22129-1) [false,false,false,false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 22129)^((22129-1)/2) ≠ 1 :=
      @power_ne_one 22129 19 ((22129-1)/2) [false,false,false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 22129)^((22129-1)/3) ≠ 1 :=
      @power_ne_one 22129 19 ((22129-1)/3) [false,false,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (19 : ZMod 22129)^((22129-1)/461) ≠ 1 :=
      @power_ne_one 22129 19 ((22129-1)/461) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime461,h461,True.intro⟩

theorem prime22157 : Nat.Prime 22157 := by
  apply prime_of_checked 22157 2 [2,2,29,191] (by decide +kernel)
  · exact @power_one 22157 2 (22157-1) [false,false,true,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22157)^((22157-1)/2) ≠ 1 :=
      @power_ne_one 22157 2 ((22157-1)/2) [false,true,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 22157)^((22157-1)/29) ≠ 1 :=
      @power_ne_one 22157 2 ((22157-1)/29) [false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 22157)^((22157-1)/191) ≠ 1 :=
      @power_ne_one 22157 2 ((22157-1)/191) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime29,h29,prime191,h191,True.intro⟩

theorem prime22229 : Nat.Prime 22229 := by
  apply prime_of_checked 22229 2 [2,2,5557] (by decide +kernel)
  · exact @power_one 22229 2 (22229-1) [false,false,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22229)^((22229-1)/2) ≠ 1 :=
      @power_ne_one 22229 2 ((22229-1)/2) [false,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5557 : (2 : ZMod 22229)^((22229-1)/5557) ≠ 1 :=
      @power_ne_one 22229 2 ((22229-1)/5557) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5557,h5557,True.intro⟩

theorem prime23143 : Nat.Prime 23143 := by
  apply prime_of_checked 23143 5 [2,3,7,19,29] (by decide +kernel)
  · exact @power_one 23143 5 (23143-1) [false,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 23143)^((23143-1)/2) ≠ 1 :=
      @power_ne_one 23143 5 ((23143-1)/2) [true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23143)^((23143-1)/3) ≠ 1 :=
      @power_ne_one 23143 5 ((23143-1)/3) [false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 23143)^((23143-1)/7) ≠ 1 :=
      @power_ne_one 23143 5 ((23143-1)/7) [false,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 23143)^((23143-1)/19) ≠ 1 :=
      @power_ne_one 23143 5 ((23143-1)/19) [false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 23143)^((23143-1)/29) ≠ 1 :=
      @power_ne_one 23143 5 ((23143-1)/29) [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime19,h19,prime29,h29,True.intro⟩

theorem prime25603 : Nat.Prime 25603 := by
  apply prime_of_checked 25603 2 [2,3,17,251] (by decide +kernel)
  · exact @power_one 25603 2 (25603-1) [false,true,false,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 25603)^((25603-1)/2) ≠ 1 :=
      @power_ne_one 25603 2 ((25603-1)/2) [true,false,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 25603)^((25603-1)/3) ≠ 1 :=
      @power_ne_one 25603 2 ((25603-1)/3) [false,true,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 25603)^((25603-1)/17) ≠ 1 :=
      @power_ne_one 25603 2 ((25603-1)/17) [false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (2 : ZMod 25603)^((25603-1)/251) ≠ 1 :=
      @power_ne_one 25603 2 ((25603-1)/251) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime251,h251,True.intro⟩

theorem prime26921 : Nat.Prime 26921 := by
  apply prime_of_checked 26921 13 [2,2,2,5,673] (by decide +kernel)
  · exact @power_one 26921 13 (26921-1) [false,false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 26921)^((26921-1)/2) ≠ 1 :=
      @power_ne_one 26921 13 ((26921-1)/2) [false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 26921)^((26921-1)/5) ≠ 1 :=
      @power_ne_one 26921 13 ((26921-1)/5) [false,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (13 : ZMod 26921)^((26921-1)/673) ≠ 1 :=
      @power_ne_one 26921 13 ((26921-1)/673) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime673,h673,True.intro⟩

theorem prime27361 : Nat.Prime 27361 := by
  apply prime_of_checked 27361 7 [2,2,2,2,2,3,3,5,19] (by decide +kernel)
  · exact @power_one 27361 7 (27361-1) [false,false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 27361)^((27361-1)/2) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/2) [false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 27361)^((27361-1)/3) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/3) [false,false,false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 27361)^((27361-1)/5) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/5) [false,false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 27361)^((27361-1)/19) ≠ 1 :=
      @power_ne_one 27361 7 ((27361-1)/19) [false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,True.intro⟩

theorem prime27431 : Nat.Prime 27431 := by
  apply prime_of_checked 27431 17 [2,5,13,211] (by decide +kernel)
  · exact @power_one 27431 17 (27431-1) [false,true,true,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 27431)^((27431-1)/2) ≠ 1 :=
      @power_ne_one 27431 17 ((27431-1)/2) [true,true,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 27431)^((27431-1)/5) ≠ 1 :=
      @power_ne_one 27431 17 ((27431-1)/5) [false,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 27431)^((27431-1)/13) ≠ 1 :=
      @power_ne_one 27431 17 ((27431-1)/13) [false,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (17 : ZMod 27431)^((27431-1)/211) ≠ 1 :=
      @power_ne_one 27431 17 ((27431-1)/211) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime211,h211,True.intro⟩

end A154258.ThreePrime91079
