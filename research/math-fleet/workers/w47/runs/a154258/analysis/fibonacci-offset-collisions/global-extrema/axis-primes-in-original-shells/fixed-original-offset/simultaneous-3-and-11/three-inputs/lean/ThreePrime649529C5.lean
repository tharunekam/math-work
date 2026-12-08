import Mathlib
import ThreePrime649529C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime7687 : Nat.Prime 7687 := by
  apply prime_of_checked 7687 6 [2,3,3,7,61] (by decide +kernel)
  · exact @power_one 7687 6 (7687-1) [false,true,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 7687)^((7687-1)/2) ≠ 1 :=
      @power_ne_one 7687 6 ((7687-1)/2) [true,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 7687)^((7687-1)/3) ≠ 1 :=
      @power_ne_one 7687 6 ((7687-1)/3) [false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 7687)^((7687-1)/7) ≠ 1 :=
      @power_ne_one 7687 6 ((7687-1)/7) [false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 7687)^((7687-1)/61) ≠ 1 :=
      @power_ne_one 7687 6 ((7687-1)/61) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime61,h61,True.intro⟩

theorem prime7757 : Nat.Prime 7757 := by
  apply prime_of_checked 7757 2 [2,2,7,277] (by decide +kernel)
  · exact @power_one 7757 2 (7757-1) [false,false,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7757)^((7757-1)/2) ≠ 1 :=
      @power_ne_one 7757 2 ((7757-1)/2) [false,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7757)^((7757-1)/7) ≠ 1 :=
      @power_ne_one 7757 2 ((7757-1)/7) [false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (2 : ZMod 7757)^((7757-1)/277) ≠ 1 :=
      @power_ne_one 7757 2 ((7757-1)/277) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime277,h277,True.intro⟩

theorem prime7817 : Nat.Prime 7817 := by
  apply prime_of_checked 7817 3 [2,2,2,977] (by decide +kernel)
  · exact @power_one 7817 3 (7817-1) [false,false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7817)^((7817-1)/2) ≠ 1 :=
      @power_ne_one 7817 3 ((7817-1)/2) [false,false,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h977 : (3 : ZMod 7817)^((7817-1)/977) ≠ 1 :=
      @power_ne_one 7817 3 ((7817-1)/977) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime977,h977,True.intro⟩

theorem prime8053 : Nat.Prime 8053 := by
  apply prime_of_checked 8053 2 [2,2,3,11,61] (by decide +kernel)
  · exact @power_one 8053 2 (8053-1) [false,false,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8053)^((8053-1)/2) ≠ 1 :=
      @power_ne_one 8053 2 ((8053-1)/2) [false,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8053)^((8053-1)/3) ≠ 1 :=
      @power_ne_one 8053 2 ((8053-1)/3) [false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 8053)^((8053-1)/11) ≠ 1 :=
      @power_ne_one 8053 2 ((8053-1)/11) [false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 8053)^((8053-1)/61) ≠ 1 :=
      @power_ne_one 8053 2 ((8053-1)/61) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime61,h61,True.intro⟩

theorem prime8191 : Nat.Prime 8191 := by
  apply prime_of_checked 8191 17 [2,3,3,5,7,13] (by decide +kernel)
  · exact @power_one 8191 17 (8191-1) [false,true,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 8191)^((8191-1)/2) ≠ 1 :=
      @power_ne_one 8191 17 ((8191-1)/2) [true,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 8191)^((8191-1)/3) ≠ 1 :=
      @power_ne_one 8191 17 ((8191-1)/3) [false,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 8191)^((8191-1)/5) ≠ 1 :=
      @power_ne_one 8191 17 ((8191-1)/5) [false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 8191)^((8191-1)/7) ≠ 1 :=
      @power_ne_one 8191 17 ((8191-1)/7) [false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 8191)^((8191-1)/13) ≠ 1 :=
      @power_ne_one 8191 17 ((8191-1)/13) [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime13,h13,True.intro⟩

theorem prime9059 : Nat.Prime 9059 := by
  apply prime_of_checked 9059 2 [2,7,647] (by decide +kernel)
  · exact @power_one 9059 2 (9059-1) [false,true,false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9059)^((9059-1)/2) ≠ 1 :=
      @power_ne_one 9059 2 ((9059-1)/2) [true,false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 9059)^((9059-1)/7) ≠ 1 :=
      @power_ne_one 9059 2 ((9059-1)/7) [false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h647 : (2 : ZMod 9059)^((9059-1)/647) ≠ 1 :=
      @power_ne_one 9059 2 ((9059-1)/647) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime647,h647,True.intro⟩

theorem prime9133 : Nat.Prime 9133 := by
  apply prime_of_checked 9133 6 [2,2,3,761] (by decide +kernel)
  · exact @power_one 9133 6 (9133-1) [false,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 9133)^((9133-1)/2) ≠ 1 :=
      @power_ne_one 9133 6 ((9133-1)/2) [false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 9133)^((9133-1)/3) ≠ 1 :=
      @power_ne_one 9133 6 ((9133-1)/3) [false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (6 : ZMod 9133)^((9133-1)/761) ≠ 1 :=
      @power_ne_one 9133 6 ((9133-1)/761) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime761,h761,True.intro⟩

theorem prime9281 : Nat.Prime 9281 := by
  apply prime_of_checked 9281 3 [2,2,2,2,2,2,5,29] (by decide +kernel)
  · exact @power_one 9281 3 (9281-1) [false,false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9281)^((9281-1)/2) ≠ 1 :=
      @power_ne_one 9281 3 ((9281-1)/2) [false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 9281)^((9281-1)/5) ≠ 1 :=
      @power_ne_one 9281 3 ((9281-1)/5) [false,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 9281)^((9281-1)/29) ≠ 1 :=
      @power_ne_one 9281 3 ((9281-1)/29) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime29,h29,True.intro⟩

theorem prime9371 : Nat.Prime 9371 := by
  apply prime_of_checked 9371 2 [2,5,937] (by decide +kernel)
  · exact @power_one 9371 2 (9371-1) [false,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9371)^((9371-1)/2) ≠ 1 :=
      @power_ne_one 9371 2 ((9371-1)/2) [true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 9371)^((9371-1)/5) ≠ 1 :=
      @power_ne_one 9371 2 ((9371-1)/5) [false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h937 : (2 : ZMod 9371)^((9371-1)/937) ≠ 1 :=
      @power_ne_one 9371 2 ((9371-1)/937) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime937,h937,True.intro⟩

theorem prime9749 : Nat.Prime 9749 := by
  apply prime_of_checked 9749 2 [2,2,2437] (by decide +kernel)
  · exact @power_one 9749 2 (9749-1) [false,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9749)^((9749-1)/2) ≠ 1 :=
      @power_ne_one 9749 2 ((9749-1)/2) [false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2437 : (2 : ZMod 9749)^((9749-1)/2437) ≠ 1 :=
      @power_ne_one 9749 2 ((9749-1)/2437) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2437,h2437,True.intro⟩

theorem prime9949 : Nat.Prime 9949 := by
  apply prime_of_checked 9949 2 [2,2,3,829] (by decide +kernel)
  · exact @power_one 9949 2 (9949-1) [false,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9949)^((9949-1)/2) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/2) [false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 9949)^((9949-1)/3) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/3) [false,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h829 : (2 : ZMod 9949)^((9949-1)/829) ≠ 1 :=
      @power_ne_one 9949 2 ((9949-1)/829) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime829,h829,True.intro⟩

theorem prime10903 : Nat.Prime 10903 := by
  apply prime_of_checked 10903 3 [2,3,23,79] (by decide +kernel)
  · exact @power_one 10903 3 (10903-1) [false,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 10903)^((10903-1)/2) ≠ 1 :=
      @power_ne_one 10903 3 ((10903-1)/2) [true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10903)^((10903-1)/3) ≠ 1 :=
      @power_ne_one 10903 3 ((10903-1)/3) [false,true,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 10903)^((10903-1)/23) ≠ 1 :=
      @power_ne_one 10903 3 ((10903-1)/23) [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 10903)^((10903-1)/79) ≠ 1 :=
      @power_ne_one 10903 3 ((10903-1)/79) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime79,h79,True.intro⟩

theorem prime11047 : Nat.Prime 11047 := by
  apply prime_of_checked 11047 3 [2,3,7,263] (by decide +kernel)
  · exact @power_one 11047 3 (11047-1) [false,true,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11047)^((11047-1)/2) ≠ 1 :=
      @power_ne_one 11047 3 ((11047-1)/2) [true,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11047)^((11047-1)/3) ≠ 1 :=
      @power_ne_one 11047 3 ((11047-1)/3) [false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 11047)^((11047-1)/7) ≠ 1 :=
      @power_ne_one 11047 3 ((11047-1)/7) [false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (3 : ZMod 11047)^((11047-1)/263) ≠ 1 :=
      @power_ne_one 11047 3 ((11047-1)/263) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime263,h263,True.intro⟩

theorem prime11801 : Nat.Prime 11801 := by
  apply prime_of_checked 11801 3 [2,2,2,5,5,59] (by decide +kernel)
  · exact @power_one 11801 3 (11801-1) [false,false,false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11801)^((11801-1)/2) ≠ 1 :=
      @power_ne_one 11801 3 ((11801-1)/2) [false,false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 11801)^((11801-1)/5) ≠ 1 :=
      @power_ne_one 11801 3 ((11801-1)/5) [false,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 11801)^((11801-1)/59) ≠ 1 :=
      @power_ne_one 11801 3 ((11801-1)/59) [false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime59,h59,True.intro⟩

theorem prime11939 : Nat.Prime 11939 := by
  apply prime_of_checked 11939 2 [2,47,127] (by decide +kernel)
  · exact @power_one 11939 2 (11939-1) [false,true,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11939)^((11939-1)/2) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/2) [true,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 11939)^((11939-1)/47) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/47) [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 11939)^((11939-1)/127) ≠ 1 :=
      @power_ne_one 11939 2 ((11939-1)/127) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime127,h127,True.intro⟩

theorem prime12097 : Nat.Prime 12097 := by
  apply prime_of_checked 12097 5 [2,2,2,2,2,2,3,3,3,7] (by decide +kernel)
  · exact @power_one 12097 5 (12097-1) [false,false,false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 12097)^((12097-1)/2) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/2) [false,false,false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 12097)^((12097-1)/3) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/3) [false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 12097)^((12097-1)/7) ≠ 1 :=
      @power_ne_one 12097 5 ((12097-1)/7) [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

theorem prime12161 : Nat.Prime 12161 := by
  apply prime_of_checked 12161 3 [2,2,2,2,2,2,2,5,19] (by decide +kernel)
  · exact @power_one 12161 3 (12161-1) [false,false,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12161)^((12161-1)/2) ≠ 1 :=
      @power_ne_one 12161 3 ((12161-1)/2) [false,false,false,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 12161)^((12161-1)/5) ≠ 1 :=
      @power_ne_one 12161 3 ((12161-1)/5) [false,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 12161)^((12161-1)/19) ≠ 1 :=
      @power_ne_one 12161 3 ((12161-1)/19) [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime19,h19,True.intro⟩

theorem prime13217 : Nat.Prime 13217 := by
  apply prime_of_checked 13217 3 [2,2,2,2,2,7,59] (by decide +kernel)
  · exact @power_one 13217 3 (13217-1) [false,false,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 13217)^((13217-1)/2) ≠ 1 :=
      @power_ne_one 13217 3 ((13217-1)/2) [false,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 13217)^((13217-1)/7) ≠ 1 :=
      @power_ne_one 13217 3 ((13217-1)/7) [false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 13217)^((13217-1)/59) ≠ 1 :=
      @power_ne_one 13217 3 ((13217-1)/59) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime59,h59,True.intro⟩

theorem prime13421 : Nat.Prime 13421 := by
  apply prime_of_checked 13421 10 [2,2,5,11,61] (by decide +kernel)
  · exact @power_one 13421 10 (13421-1) [false,false,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 13421)^((13421-1)/2) ≠ 1 :=
      @power_ne_one 13421 10 ((13421-1)/2) [false,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 13421)^((13421-1)/5) ≠ 1 :=
      @power_ne_one 13421 10 ((13421-1)/5) [false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 13421)^((13421-1)/11) ≠ 1 :=
      @power_ne_one 13421 10 ((13421-1)/11) [false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (10 : ZMod 13421)^((13421-1)/61) ≠ 1 :=
      @power_ne_one 13421 10 ((13421-1)/61) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime61,h61,True.intro⟩

theorem prime13829 : Nat.Prime 13829 := by
  apply prime_of_checked 13829 2 [2,2,3457] (by decide +kernel)
  · exact @power_one 13829 2 (13829-1) [false,false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13829)^((13829-1)/2) ≠ 1 :=
      @power_ne_one 13829 2 ((13829-1)/2) [false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3457 : (2 : ZMod 13829)^((13829-1)/3457) ≠ 1 :=
      @power_ne_one 13829 2 ((13829-1)/3457) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3457,h3457,True.intro⟩

theorem prime14149 : Nat.Prime 14149 := by
  apply prime_of_checked 14149 6 [2,2,3,3,3,131] (by decide +kernel)
  · exact @power_one 14149 6 (14149-1) [false,false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 14149)^((14149-1)/2) ≠ 1 :=
      @power_ne_one 14149 6 ((14149-1)/2) [false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 14149)^((14149-1)/3) ≠ 1 :=
      @power_ne_one 14149 6 ((14149-1)/3) [false,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (6 : ZMod 14149)^((14149-1)/131) ≠ 1 :=
      @power_ne_one 14149 6 ((14149-1)/131) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime131,h131,True.intro⟩

theorem prime14813 : Nat.Prime 14813 := by
  apply prime_of_checked 14813 2 [2,2,7,23,23] (by decide +kernel)
  · exact @power_one 14813 2 (14813-1) [false,false,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14813)^((14813-1)/2) ≠ 1 :=
      @power_ne_one 14813 2 ((14813-1)/2) [false,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 14813)^((14813-1)/7) ≠ 1 :=
      @power_ne_one 14813 2 ((14813-1)/7) [false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 14813)^((14813-1)/23) ≠ 1 :=
      @power_ne_one 14813 2 ((14813-1)/23) [false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime23,h23,prime23,h23,True.intro⟩

theorem prime15073 : Nat.Prime 15073 := by
  apply prime_of_checked 15073 5 [2,2,2,2,2,3,157] (by decide +kernel)
  · exact @power_one 15073 5 (15073-1) [false,false,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15073)^((15073-1)/2) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/2) [false,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15073)^((15073-1)/3) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/3) [false,false,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (5 : ZMod 15073)^((15073-1)/157) ≠ 1 :=
      @power_ne_one 15073 5 ((15073-1)/157) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime157,h157,True.intro⟩

theorem prime15173 : Nat.Prime 15173 := by
  apply prime_of_checked 15173 2 [2,2,3793] (by decide +kernel)
  · exact @power_one 15173 2 (15173-1) [false,false,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15173)^((15173-1)/2) ≠ 1 :=
      @power_ne_one 15173 2 ((15173-1)/2) [false,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3793 : (2 : ZMod 15173)^((15173-1)/3793) ≠ 1 :=
      @power_ne_one 15173 2 ((15173-1)/3793) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3793,h3793,True.intro⟩

theorem prime15859 : Nat.Prime 15859 := by
  apply prime_of_checked 15859 2 [2,3,3,881] (by decide +kernel)
  · exact @power_one 15859 2 (15859-1) [false,true,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15859)^((15859-1)/2) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/2) [true,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15859)^((15859-1)/3) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/3) [false,true,true,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h881 : (2 : ZMod 15859)^((15859-1)/881) ≠ 1 :=
      @power_ne_one 15859 2 ((15859-1)/881) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime881,h881,True.intro⟩

theorem prime16937 : Nat.Prime 16937 := by
  apply prime_of_checked 16937 3 [2,2,2,29,73] (by decide +kernel)
  · exact @power_one 16937 3 (16937-1) [false,false,false,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 16937)^((16937-1)/2) ≠ 1 :=
      @power_ne_one 16937 3 ((16937-1)/2) [false,false,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 16937)^((16937-1)/29) ≠ 1 :=
      @power_ne_one 16937 3 ((16937-1)/29) [false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 16937)^((16937-1)/73) ≠ 1 :=
      @power_ne_one 16937 3 ((16937-1)/73) [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime73,h73,True.intro⟩

theorem prime16963 : Nat.Prime 16963 := by
  apply prime_of_checked 16963 2 [2,3,11,257] (by decide +kernel)
  · exact @power_one 16963 2 (16963-1) [false,true,false,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 16963)^((16963-1)/2) ≠ 1 :=
      @power_ne_one 16963 2 ((16963-1)/2) [true,false,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 16963)^((16963-1)/3) ≠ 1 :=
      @power_ne_one 16963 2 ((16963-1)/3) [false,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 16963)^((16963-1)/11) ≠ 1 :=
      @power_ne_one 16963 2 ((16963-1)/11) [false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (2 : ZMod 16963)^((16963-1)/257) ≠ 1 :=
      @power_ne_one 16963 2 ((16963-1)/257) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime257,h257,True.intro⟩

theorem prime18131 : Nat.Prime 18131 := by
  apply prime_of_checked 18131 7 [2,5,7,7,37] (by decide +kernel)
  · exact @power_one 18131 7 (18131-1) [false,true,false,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 18131)^((18131-1)/2) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/2) [true,false,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 18131)^((18131-1)/5) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/5) [false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 18131)^((18131-1)/7) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/7) [false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 18131)^((18131-1)/37) ≠ 1 :=
      @power_ne_one 18131 7 ((18131-1)/37) [false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime7,h7,prime37,h37,True.intro⟩

theorem prime18743 : Nat.Prime 18743 := by
  apply prime_of_checked 18743 5 [2,9371] (by decide +kernel)
  · exact @power_one 18743 5 (18743-1) [false,true,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 18743)^((18743-1)/2) ≠ 1 :=
      @power_ne_one 18743 5 ((18743-1)/2) [true,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9371 : (5 : ZMod 18743)^((18743-1)/9371) ≠ 1 :=
      @power_ne_one 18743 5 ((18743-1)/9371) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime9371,h9371,True.intro⟩

theorem prime19163 : Nat.Prime 19163 := by
  apply prime_of_checked 19163 2 [2,11,13,67] (by decide +kernel)
  · exact @power_one 19163 2 (19163-1) [false,true,false,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19163)^((19163-1)/2) ≠ 1 :=
      @power_ne_one 19163 2 ((19163-1)/2) [true,false,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 19163)^((19163-1)/11) ≠ 1 :=
      @power_ne_one 19163 2 ((19163-1)/11) [false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 19163)^((19163-1)/13) ≠ 1 :=
      @power_ne_one 19163 2 ((19163-1)/13) [false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 19163)^((19163-1)/67) ≠ 1 :=
      @power_ne_one 19163 2 ((19163-1)/67) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime13,h13,prime67,h67,True.intro⟩

theorem prime20641 : Nat.Prime 20641 := by
  apply prime_of_checked 20641 7 [2,2,2,2,2,3,5,43] (by decide +kernel)
  · exact @power_one 20641 7 (20641-1) [false,false,false,false,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 20641)^((20641-1)/2) ≠ 1 :=
      @power_ne_one 20641 7 ((20641-1)/2) [false,false,false,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 20641)^((20641-1)/3) ≠ 1 :=
      @power_ne_one 20641 7 ((20641-1)/3) [false,false,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 20641)^((20641-1)/5) ≠ 1 :=
      @power_ne_one 20641 7 ((20641-1)/5) [false,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 20641)^((20641-1)/43) ≠ 1 :=
      @power_ne_one 20641 7 ((20641-1)/43) [false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime43,h43,True.intro⟩

theorem prime21157 : Nat.Prime 21157 := by
  apply prime_of_checked 21157 2 [2,2,3,41,43] (by decide +kernel)
  · exact @power_one 21157 2 (21157-1) [false,false,true,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21157)^((21157-1)/2) ≠ 1 :=
      @power_ne_one 21157 2 ((21157-1)/2) [false,true,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 21157)^((21157-1)/3) ≠ 1 :=
      @power_ne_one 21157 2 ((21157-1)/3) [false,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 21157)^((21157-1)/41) ≠ 1 :=
      @power_ne_one 21157 2 ((21157-1)/41) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 21157)^((21157-1)/43) ≠ 1 :=
      @power_ne_one 21157 2 ((21157-1)/43) [false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime41,h41,prime43,h43,True.intro⟩

theorem prime23509 : Nat.Prime 23509 := by
  apply prime_of_checked 23509 2 [2,2,3,3,653] (by decide +kernel)
  · exact @power_one 23509 2 (23509-1) [false,false,true,false,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23509)^((23509-1)/2) ≠ 1 :=
      @power_ne_one 23509 2 ((23509-1)/2) [false,true,false,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 23509)^((23509-1)/3) ≠ 1 :=
      @power_ne_one 23509 2 ((23509-1)/3) [false,false,true,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h653 : (2 : ZMod 23509)^((23509-1)/653) ≠ 1 :=
      @power_ne_one 23509 2 ((23509-1)/653) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime653,h653,True.intro⟩

theorem prime25073 : Nat.Prime 25073 := by
  apply prime_of_checked 25073 3 [2,2,2,2,1567] (by decide +kernel)
  · exact @power_one 25073 3 (25073-1) [false,false,false,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 25073)^((25073-1)/2) ≠ 1 :=
      @power_ne_one 25073 3 ((25073-1)/2) [false,false,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1567 : (3 : ZMod 25073)^((25073-1)/1567) ≠ 1 :=
      @power_ne_one 25073 3 ((25073-1)/1567) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime1567,h1567,True.intro⟩

theorem prime27191 : Nat.Prime 27191 := by
  apply prime_of_checked 27191 26 [2,5,2719] (by decide +kernel)
  · exact @power_one 27191 26 (27191-1) [false,true,true,false,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (26 : ZMod 27191)^((27191-1)/2) ≠ 1 :=
      @power_ne_one 27191 26 ((27191-1)/2) [true,true,false,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (26 : ZMod 27191)^((27191-1)/5) ≠ 1 :=
      @power_ne_one 27191 26 ((27191-1)/5) [false,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2719 : (26 : ZMod 27191)^((27191-1)/2719) ≠ 1 :=
      @power_ne_one 27191 26 ((27191-1)/2719) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime2719,h2719,True.intro⟩

theorem prime28621 : Nat.Prime 28621 := by
  apply prime_of_checked 28621 13 [2,2,3,3,3,5,53] (by decide +kernel)
  · exact @power_one 28621 13 (28621-1) [false,false,true,true,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 28621)^((28621-1)/2) ≠ 1 :=
      @power_ne_one 28621 13 ((28621-1)/2) [false,true,true,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 28621)^((28621-1)/3) ≠ 1 :=
      @power_ne_one 28621 13 ((28621-1)/3) [false,false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 28621)^((28621-1)/5) ≠ 1 :=
      @power_ne_one 28621 13 ((28621-1)/5) [false,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (13 : ZMod 28621)^((28621-1)/53) ≠ 1 :=
      @power_ne_one 28621 13 ((28621-1)/53) [false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime53,h53,True.intro⟩

theorem prime29863 : Nat.Prime 29863 := by
  apply prime_of_checked 29863 10 [2,3,3,3,7,79] (by decide +kernel)
  · exact @power_one 29863 10 (29863-1) [false,true,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 29863)^((29863-1)/2) ≠ 1 :=
      @power_ne_one 29863 10 ((29863-1)/2) [true,true,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 29863)^((29863-1)/3) ≠ 1 :=
      @power_ne_one 29863 10 ((29863-1)/3) [false,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 29863)^((29863-1)/7) ≠ 1 :=
      @power_ne_one 29863 10 ((29863-1)/7) [false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (10 : ZMod 29863)^((29863-1)/79) ≠ 1 :=
      @power_ne_one 29863 10 ((29863-1)/79) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime79,h79,True.intro⟩

theorem prime31183 : Nat.Prime 31183 := by
  apply prime_of_checked 31183 3 [2,3,5197] (by decide +kernel)
  · exact @power_one 31183 3 (31183-1) [false,true,true,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 31183)^((31183-1)/2) ≠ 1 :=
      @power_ne_one 31183 3 ((31183-1)/2) [true,true,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 31183)^((31183-1)/3) ≠ 1 :=
      @power_ne_one 31183 3 ((31183-1)/3) [false,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5197 : (3 : ZMod 31183)^((31183-1)/5197) ≠ 1 :=
      @power_ne_one 31183 3 ((31183-1)/5197) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5197,h5197,True.intro⟩

theorem prime32797 : Nat.Prime 32797 := by
  apply prime_of_checked 32797 2 [2,2,3,3,911] (by decide +kernel)
  · exact @power_one 32797 2 (32797-1) [false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 32797)^((32797-1)/2) ≠ 1 :=
      @power_ne_one 32797 2 ((32797-1)/2) [false,true,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 32797)^((32797-1)/3) ≠ 1 :=
      @power_ne_one 32797 2 ((32797-1)/3) [false,false,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h911 : (2 : ZMod 32797)^((32797-1)/911) ≠ 1 :=
      @power_ne_one 32797 2 ((32797-1)/911) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime911,h911,True.intro⟩

theorem prime36313 : Nat.Prime 36313 := by
  apply prime_of_checked 36313 5 [2,2,2,3,17,89] (by decide +kernel)
  · exact @power_one 36313 5 (36313-1) [false,false,false,true,true,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 36313)^((36313-1)/2) ≠ 1 :=
      @power_ne_one 36313 5 ((36313-1)/2) [false,false,true,true,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 36313)^((36313-1)/3) ≠ 1 :=
      @power_ne_one 36313 5 ((36313-1)/3) [false,false,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 36313)^((36313-1)/17) ≠ 1 :=
      @power_ne_one 36313 5 ((36313-1)/17) [false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (5 : ZMod 36313)^((36313-1)/89) ≠ 1 :=
      @power_ne_one 36313 5 ((36313-1)/89) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime89,h89,True.intro⟩

end A154258.ThreePrime649529
