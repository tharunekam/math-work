import Mathlib
import ThreePrime327583C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime5634108721 : Nat.Prime 5634108721 := by
  apply prime_of_checked 5634108721 7 [2,2,2,2,3,3,5,17,293,1571] (by decide +kernel)
  · exact @power_one 5634108721 7 (5634108721-1) [false,false,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5634108721)^((5634108721-1)/2) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/2) [false,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5634108721)^((5634108721-1)/3) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/3) [false,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 5634108721)^((5634108721-1)/5) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/5) [false,false,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 5634108721)^((5634108721-1)/17) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/17) [false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (7 : ZMod 5634108721)^((5634108721-1)/293) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/293) [false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1571 : (7 : ZMod 5634108721)^((5634108721-1)/1571) ≠ 1 :=
      @power_ne_one 5634108721 7 ((5634108721-1)/1571) [false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime17,h17,prime293,h293,prime1571,h1571,True.intro⟩

theorem prime5961701209 : Nat.Prime 5961701209 := by
  apply prime_of_checked 5961701209 11 [2,2,2,3,248404217] (by decide +kernel)
  · exact @power_one 5961701209 11 (5961701209-1) [false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 5961701209)^((5961701209-1)/2) ≠ 1 :=
      @power_ne_one 5961701209 11 ((5961701209-1)/2) [false,false,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 5961701209)^((5961701209-1)/3) ≠ 1 :=
      @power_ne_one 5961701209 11 ((5961701209-1)/3) [false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h248404217 : (11 : ZMod 5961701209)^((5961701209-1)/248404217) ≠ 1 :=
      @power_ne_one 5961701209 11 ((5961701209-1)/248404217) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime248404217,h248404217,True.intro⟩

theorem prime6243544193 : Nat.Prime 6243544193 := by
  apply prime_of_checked 6243544193 3 [2,2,2,2,2,2,2,83,359,1637] (by decide +kernel)
  · exact @power_one 6243544193 3 (6243544193-1) [false,false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6243544193)^((6243544193-1)/2) ≠ 1 :=
      @power_ne_one 6243544193 3 ((6243544193-1)/2) [false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 6243544193)^((6243544193-1)/83) ≠ 1 :=
      @power_ne_one 6243544193 3 ((6243544193-1)/83) [false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (3 : ZMod 6243544193)^((6243544193-1)/359) ≠ 1 :=
      @power_ne_one 6243544193 3 ((6243544193-1)/359) [false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1637 : (3 : ZMod 6243544193)^((6243544193-1)/1637) ≠ 1 :=
      @power_ne_one 6243544193 3 ((6243544193-1)/1637) [false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime83,h83,prime359,h359,prime1637,h1637,True.intro⟩

theorem prime6306743803 : Nat.Prime 6306743803 := by
  apply prime_of_checked 6306743803 3 [2,3,383,2744449] (by decide +kernel)
  · exact @power_one 6306743803 3 (6306743803-1) [false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6306743803)^((6306743803-1)/2) ≠ 1 :=
      @power_ne_one 6306743803 3 ((6306743803-1)/2) [true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 6306743803)^((6306743803-1)/3) ≠ 1 :=
      @power_ne_one 6306743803 3 ((6306743803-1)/3) [false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h383 : (3 : ZMod 6306743803)^((6306743803-1)/383) ≠ 1 :=
      @power_ne_one 6306743803 3 ((6306743803-1)/383) [false,true,true,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2744449 : (3 : ZMod 6306743803)^((6306743803-1)/2744449) ≠ 1 :=
      @power_ne_one 6306743803 3 ((6306743803-1)/2744449) [false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime383,h383,prime2744449,h2744449,True.intro⟩

theorem prime6306779249 : Nat.Prime 6306779249 := by
  apply prime_of_checked 6306779249 3 [2,2,2,2,7,11,5119139] (by decide +kernel)
  · exact @power_one 6306779249 3 (6306779249-1) [false,false,false,false,true,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6306779249)^((6306779249-1)/2) ≠ 1 :=
      @power_ne_one 6306779249 3 ((6306779249-1)/2) [false,false,false,true,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 6306779249)^((6306779249-1)/7) ≠ 1 :=
      @power_ne_one 6306779249 3 ((6306779249-1)/7) [false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 6306779249)^((6306779249-1)/11) ≠ 1 :=
      @power_ne_one 6306779249 3 ((6306779249-1)/11) [false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5119139 : (3 : ZMod 6306779249)^((6306779249-1)/5119139) ≠ 1 :=
      @power_ne_one 6306779249 3 ((6306779249-1)/5119139) [false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime11,h11,prime5119139,h5119139,True.intro⟩

theorem prime6306790163 : Nat.Prime 6306790163 := by
  apply prime_of_checked 6306790163 2 [2,3153395081] (by decide +kernel)
  · exact @power_one 6306790163 2 (6306790163-1) [false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6306790163)^((6306790163-1)/2) ≠ 1 :=
      @power_ne_one 6306790163 2 ((6306790163-1)/2) [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3153395081 : (2 : ZMod 6306790163)^((6306790163-1)/3153395081) ≠ 1 :=
      @power_ne_one 6306790163 2 ((6306790163-1)/3153395081) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3153395081,h3153395081,True.intro⟩

theorem prime6873059119 : Nat.Prime 6873059119 := by
  apply prime_of_checked 6873059119 6 [2,3,3671,312043] (by decide +kernel)
  · exact @power_one 6873059119 6 (6873059119-1) [false,true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 6873059119)^((6873059119-1)/2) ≠ 1 :=
      @power_ne_one 6873059119 6 ((6873059119-1)/2) [true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 6873059119)^((6873059119-1)/3) ≠ 1 :=
      @power_ne_one 6873059119 6 ((6873059119-1)/3) [false,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3671 : (6 : ZMod 6873059119)^((6873059119-1)/3671) ≠ 1 :=
      @power_ne_one 6873059119 6 ((6873059119-1)/3671) [false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h312043 : (6 : ZMod 6873059119)^((6873059119-1)/312043) ≠ 1 :=
      @power_ne_one 6873059119 6 ((6873059119-1)/312043) [false,true,false,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3671,h3671,prime312043,h312043,True.intro⟩

theorem prime10699693981 : Nat.Prime 10699693981 := by
  apply prime_of_checked 10699693981 10 [2,2,3,5,107,1666619] (by decide +kernel)
  · exact @power_one 10699693981 10 (10699693981-1) [false,false,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 10699693981)^((10699693981-1)/2) ≠ 1 :=
      @power_ne_one 10699693981 10 ((10699693981-1)/2) [false,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 10699693981)^((10699693981-1)/3) ≠ 1 :=
      @power_ne_one 10699693981 10 ((10699693981-1)/3) [false,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 10699693981)^((10699693981-1)/5) ≠ 1 :=
      @power_ne_one 10699693981 10 ((10699693981-1)/5) [false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (10 : ZMod 10699693981)^((10699693981-1)/107) ≠ 1 :=
      @power_ne_one 10699693981 10 ((10699693981-1)/107) [false,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1666619 : (10 : ZMod 10699693981)^((10699693981-1)/1666619) ≠ 1 :=
      @power_ne_one 10699693981 10 ((10699693981-1)/1666619) [false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime107,h107,prime1666619,h1666619,True.intro⟩

theorem prime11455097831 : Nat.Prime 11455097831 := by
  apply prime_of_checked 11455097831 7 [2,5,11,11,41,233,991] (by decide +kernel)
  · exact @power_one 11455097831 7 (11455097831-1) [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11455097831)^((11455097831-1)/2) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/2) [true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 11455097831)^((11455097831-1)/5) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/5) [false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 11455097831)^((11455097831-1)/11) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/11) [false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (7 : ZMod 11455097831)^((11455097831-1)/41) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/41) [false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (7 : ZMod 11455097831)^((11455097831-1)/233) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/233) [false,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h991 : (7 : ZMod 11455097831)^((11455097831-1)/991) ≠ 1 :=
      @power_ne_one 11455097831 7 ((11455097831-1)/991) [false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime11,h11,prime41,h41,prime233,h233,prime991,h991,True.intro⟩

theorem prime15414300019 : Nat.Prime 15414300019 := by
  apply prime_of_checked 15414300019 3 [2,3,3,13,65873077] (by decide +kernel)
  · exact @power_one 15414300019 3 (15414300019-1) [false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 15414300019)^((15414300019-1)/2) ≠ 1 :=
      @power_ne_one 15414300019 3 ((15414300019-1)/2) [true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 15414300019)^((15414300019-1)/3) ≠ 1 :=
      @power_ne_one 15414300019 3 ((15414300019-1)/3) [false,true,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 15414300019)^((15414300019-1)/13) ≠ 1 :=
      @power_ne_one 15414300019 3 ((15414300019-1)/13) [false,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h65873077 : (3 : ZMod 15414300019)^((15414300019-1)/65873077) ≠ 1 :=
      @power_ne_one 15414300019 3 ((15414300019-1)/65873077) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime65873077,h65873077,True.intro⟩

theorem prime17885102941 : Nat.Prime 17885102941 := by
  apply prime_of_checked 17885102941 2 [2,2,3,3,3,3,5,541,20407] (by decide +kernel)
  · exact @power_one 17885102941 2 (17885102941-1) [false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 17885102941)^((17885102941-1)/2) ≠ 1 :=
      @power_ne_one 17885102941 2 ((17885102941-1)/2) [false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17885102941)^((17885102941-1)/3) ≠ 1 :=
      @power_ne_one 17885102941 2 ((17885102941-1)/3) [false,false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 17885102941)^((17885102941-1)/5) ≠ 1 :=
      @power_ne_one 17885102941 2 ((17885102941-1)/5) [false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h541 : (2 : ZMod 17885102941)^((17885102941-1)/541) ≠ 1 :=
      @power_ne_one 17885102941 2 ((17885102941-1)/541) [false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h20407 : (2 : ZMod 17885102941)^((17885102941-1)/20407) ≠ 1 :=
      @power_ne_one 17885102941 2 ((17885102941-1)/20407) [false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime541,h541,prime20407,h20407,True.intro⟩

theorem prime17885103191 : Nat.Prime 17885103191 := by
  apply prime_of_checked 17885103191 13 [2,5,883,2025493] (by decide +kernel)
  · exact @power_one 17885103191 13 (17885103191-1) [false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 17885103191)^((17885103191-1)/2) ≠ 1 :=
      @power_ne_one 17885103191 13 ((17885103191-1)/2) [true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 17885103191)^((17885103191-1)/5) ≠ 1 :=
      @power_ne_one 17885103191 13 ((17885103191-1)/5) [false,true,true,true,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h883 : (13 : ZMod 17885103191)^((17885103191-1)/883) ≠ 1 :=
      @power_ne_one 17885103191 13 ((17885103191-1)/883) [false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2025493 : (13 : ZMod 17885103191)^((17885103191-1)/2025493) ≠ 1 :=
      @power_ne_one 17885103191 13 ((17885103191-1)/2025493) [false,true,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime883,h883,prime2025493,h2025493,True.intro⟩

theorem prime20729371099 : Nat.Prime 20729371099 := by
  apply prime_of_checked 20729371099 3 [2,3,89,101,197,1951] (by decide +kernel)
  · exact @power_one 20729371099 3 (20729371099-1) [false,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 20729371099)^((20729371099-1)/2) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/2) [true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 20729371099)^((20729371099-1)/3) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/3) [false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 20729371099)^((20729371099-1)/89) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/89) [false,true,false,true,false,true,true,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 20729371099)^((20729371099-1)/101) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/101) [false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (3 : ZMod 20729371099)^((20729371099-1)/197) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/197) [false,true,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1951 : (3 : ZMod 20729371099)^((20729371099-1)/1951) ≠ 1 :=
      @power_ne_one 20729371099 3 ((20729371099-1)/1951) [false,true,true,false,false,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime89,h89,prime101,h101,prime197,h197,prime1951,h1951,True.intro⟩

theorem prime20729371123 : Nat.Prime 20729371123 := by
  apply prime_of_checked 20729371123 2 [2,3,3,3,3,3,42653027] (by decide +kernel)
  · exact @power_one 20729371123 2 (20729371123-1) [false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 20729371123)^((20729371123-1)/2) ≠ 1 :=
      @power_ne_one 20729371123 2 ((20729371123-1)/2) [true,false,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 20729371123)^((20729371123-1)/3) ≠ 1 :=
      @power_ne_one 20729371123 2 ((20729371123-1)/3) [false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h42653027 : (2 : ZMod 20729371123)^((20729371123-1)/42653027) ≠ 1 :=
      @power_ne_one 20729371123 2 ((20729371123-1)/42653027) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime42653027,h42653027,True.intro⟩

theorem prime21043050187 : Nat.Prime 21043050187 := by
  apply prime_of_checked 21043050187 5 [2,3,3507175031] (by decide +kernel)
  · exact @power_one 21043050187 5 (21043050187-1) [false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 21043050187)^((21043050187-1)/2) ≠ 1 :=
      @power_ne_one 21043050187 5 ((21043050187-1)/2) [true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 21043050187)^((21043050187-1)/3) ≠ 1 :=
      @power_ne_one 21043050187 5 ((21043050187-1)/3) [false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3507175031 : (5 : ZMod 21043050187)^((21043050187-1)/3507175031) ≠ 1 :=
      @power_ne_one 21043050187 5 ((21043050187-1)/3507175031) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3507175031,h3507175031,True.intro⟩

theorem prime26826224569 : Nat.Prime 26826224569 := by
  apply prime_of_checked 26826224569 37 [2,2,2,3,11,13,109,71711] (by decide +kernel)
  · exact @power_one 26826224569 37 (26826224569-1) [false,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (37 : ZMod 26826224569)^((26826224569-1)/2) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/2) [false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (37 : ZMod 26826224569)^((26826224569-1)/3) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/3) [false,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (37 : ZMod 26826224569)^((26826224569-1)/11) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/11) [false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (37 : ZMod 26826224569)^((26826224569-1)/13) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/13) [false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (37 : ZMod 26826224569)^((26826224569-1)/109) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/109) [false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71711 : (37 : ZMod 26826224569)^((26826224569-1)/71711) ≠ 1 :=
      @power_ne_one 26826224569 37 ((26826224569-1)/71711) [false,false,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime13,h13,prime109,h109,prime71711,h71711,True.intro⟩

theorem prime34282505513 : Nat.Prime 34282505513 := by
  apply prime_of_checked 34282505513 3 [2,2,2,677,6329857] (by decide +kernel)
  · exact @power_one 34282505513 3 (34282505513-1) [false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 34282505513)^((34282505513-1)/2) ≠ 1 :=
      @power_ne_one 34282505513 3 ((34282505513-1)/2) [false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h677 : (3 : ZMod 34282505513)^((34282505513-1)/677) ≠ 1 :=
      @power_ne_one 34282505513 3 ((34282505513-1)/677) [false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6329857 : (3 : ZMod 34282505513)^((34282505513-1)/6329857) ≠ 1 :=
      @power_ne_one 34282505513 3 ((34282505513-1)/6329857) [false,false,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime677,h677,prime6329857,h6329857,True.intro⟩

theorem prime49762601393 : Nat.Prime 49762601393 := by
  apply prime_of_checked 49762601393 3 [2,2,2,2,7,444308941] (by decide +kernel)
  · exact @power_one 49762601393 3 (49762601393-1) [false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 49762601393)^((49762601393-1)/2) ≠ 1 :=
      @power_ne_one 49762601393 3 ((49762601393-1)/2) [false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 49762601393)^((49762601393-1)/7) ≠ 1 :=
      @power_ne_one 49762601393 3 ((49762601393-1)/7) [false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h444308941 : (3 : ZMod 49762601393)^((49762601393-1)/444308941) ≠ 1 :=
      @power_ne_one 49762601393 3 ((49762601393-1)/444308941) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime444308941,h444308941,True.intro⟩

theorem prime53655216701 : Nat.Prime 53655216701 := by
  apply prime_of_checked 53655216701 2 [2,2,5,5,233,2302799] (by decide +kernel)
  · exact @power_one 53655216701 2 (53655216701-1) [false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 53655216701)^((53655216701-1)/2) ≠ 1 :=
      @power_ne_one 53655216701 2 ((53655216701-1)/2) [false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 53655216701)^((53655216701-1)/5) ≠ 1 :=
      @power_ne_one 53655216701 2 ((53655216701-1)/5) [false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 53655216701)^((53655216701-1)/233) ≠ 1 :=
      @power_ne_one 53655216701 2 ((53655216701-1)/233) [false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2302799 : (2 : ZMod 53655216701)^((53655216701-1)/2302799) ≠ 1 :=
      @power_ne_one 53655216701 2 ((53655216701-1)/2302799) [false,false,true,false,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime233,h233,prime2302799,h2302799,True.intro⟩

theorem prime53655263069 : Nat.Prime 53655263069 := by
  apply prime_of_checked 53655263069 3 [2,2,11,151,8075747] (by decide +kernel)
  · exact @power_one 53655263069 3 (53655263069-1) [false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 53655263069)^((53655263069-1)/2) ≠ 1 :=
      @power_ne_one 53655263069 3 ((53655263069-1)/2) [false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 53655263069)^((53655263069-1)/11) ≠ 1 :=
      @power_ne_one 53655263069 3 ((53655263069-1)/11) [false,false,true,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 53655263069)^((53655263069-1)/151) ≠ 1 :=
      @power_ne_one 53655263069 3 ((53655263069-1)/151) [false,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8075747 : (3 : ZMod 53655263069)^((53655263069-1)/8075747) ≠ 1 :=
      @power_ne_one 53655263069 3 ((53655263069-1)/8075747) [false,false,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime151,h151,prime8075747,h8075747,True.intro⟩

theorem prime60951849143 : Nat.Prime 60951849143 := by
  apply prime_of_checked 60951849143 5 [2,31,983094341] (by decide +kernel)
  · exact @power_one 60951849143 5 (60951849143-1) [false,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 60951849143)^((60951849143-1)/2) ≠ 1 :=
      @power_ne_one 60951849143 5 ((60951849143-1)/2) [true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 60951849143)^((60951849143-1)/31) ≠ 1 :=
      @power_ne_one 60951849143 5 ((60951849143-1)/31) [false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h983094341 : (5 : ZMod 60951849143)^((60951849143-1)/983094341) ≠ 1 :=
      @power_ne_one 60951849143 5 ((60951849143-1)/983094341) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime983094341,h983094341,True.intro⟩

theorem prime68565011027 : Nat.Prime 68565011027 := by
  apply prime_of_checked 68565011027 2 [2,34282505513] (by decide +kernel)
  · exact @power_one 68565011027 2 (68565011027-1) [false,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 68565011027)^((68565011027-1)/2) ≠ 1 :=
      @power_ne_one 68565011027 2 ((68565011027-1)/2) [true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h34282505513 : (2 : ZMod 68565011027)^((68565011027-1)/34282505513) ≠ 1 :=
      @power_ne_one 68565011027 2 ((68565011027-1)/34282505513) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime34282505513,h34282505513,True.intro⟩

theorem prime68730586987 : Nat.Prime 68730586987 := by
  apply prime_of_checked 68730586987 3 [2,3,11455097831] (by decide +kernel)
  · exact @power_one 68730586987 3 (68730586987-1) [false,true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 68730586987)^((68730586987-1)/2) ≠ 1 :=
      @power_ne_one 68730586987 3 ((68730586987-1)/2) [true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 68730586987)^((68730586987-1)/3) ≠ 1 :=
      @power_ne_one 68730586987 3 ((68730586987-1)/3) [false,true,true,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11455097831 : (3 : ZMod 68730586987)^((68730586987-1)/11455097831) ≠ 1 :=
      @power_ne_one 68730586987 3 ((68730586987-1)/11455097831) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11455097831,h11455097831,True.intro⟩

theorem prime68730590189 : Nat.Prime 68730590189 := by
  apply prime_of_checked 68730590189 2 [2,2,13,1489,887671] (by decide +kernel)
  · exact @power_one 68730590189 2 (68730590189-1) [false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 68730590189)^((68730590189-1)/2) ≠ 1 :=
      @power_ne_one 68730590189 2 ((68730590189-1)/2) [false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 68730590189)^((68730590189-1)/13) ≠ 1 :=
      @power_ne_one 68730590189 2 ((68730590189-1)/13) [false,false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1489 : (2 : ZMod 68730590189)^((68730590189-1)/1489) ≠ 1 :=
      @power_ne_one 68730590189 2 ((68730590189-1)/1489) [false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h887671 : (2 : ZMod 68730590189)^((68730590189-1)/887671) ≠ 1 :=
      @power_ne_one 68730590189 2 ((68730590189-1)/887671) [false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime1489,h1489,prime887671,h887671,True.intro⟩

theorem prime68730591079 : Nat.Prime 68730591079 := by
  apply prime_of_checked 68730591079 3 [2,3,3,29,79,1291,1291] (by decide +kernel)
  · exact @power_one 68730591079 3 (68730591079-1) [false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 68730591079)^((68730591079-1)/2) ≠ 1 :=
      @power_ne_one 68730591079 3 ((68730591079-1)/2) [true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 68730591079)^((68730591079-1)/3) ≠ 1 :=
      @power_ne_one 68730591079 3 ((68730591079-1)/3) [false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 68730591079)^((68730591079-1)/29) ≠ 1 :=
      @power_ne_one 68730591079 3 ((68730591079-1)/29) [false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 68730591079)^((68730591079-1)/79) ≠ 1 :=
      @power_ne_one 68730591079 3 ((68730591079-1)/79) [false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1291 : (3 : ZMod 68730591079)^((68730591079-1)/1291) ≠ 1 :=
      @power_ne_one 68730591079 3 ((68730591079-1)/1291) [false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime29,h29,prime79,h79,prime1291,h1291,prime1291,h1291,True.intro⟩

theorem prime68730591191 : Nat.Prime 68730591191 := by
  apply prime_of_checked 68730591191 11 [2,5,6873059119] (by decide +kernel)
  · exact @power_one 68730591191 11 (68730591191-1) [false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 68730591191)^((68730591191-1)/2) ≠ 1 :=
      @power_ne_one 68730591191 11 ((68730591191-1)/2) [true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 68730591191)^((68730591191-1)/5) ≠ 1 :=
      @power_ne_one 68730591191 11 ((68730591191-1)/5) [false,true,true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6873059119 : (11 : ZMod 68730591191)^((68730591191-1)/6873059119) ≠ 1 :=
      @power_ne_one 68730591191 11 ((68730591191-1)/6873059119) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime6873059119,h6873059119,True.intro⟩

theorem prime74359321081 : Nat.Prime 74359321081 := by
  apply prime_of_checked 74359321081 13 [2,2,2,3,5,11,23,29,84457] (by decide +kernel)
  · exact @power_one 74359321081 13 (74359321081-1) [false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 74359321081)^((74359321081-1)/2) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/2) [false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 74359321081)^((74359321081-1)/3) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/3) [false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 74359321081)^((74359321081-1)/5) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/5) [false,false,false,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 74359321081)^((74359321081-1)/11) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/11) [false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 74359321081)^((74359321081-1)/23) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/23) [false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (13 : ZMod 74359321081)^((74359321081-1)/29) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/29) [false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h84457 : (13 : ZMod 74359321081)^((74359321081-1)/84457) ≠ 1 :=
      @power_ne_one 74359321081 13 ((74359321081-1)/84457) [false,false,false,true,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime23,h23,prime29,h29,prime84457,h84457,True.intro⟩

theorem prime74359341737 : Nat.Prime 74359341737 := by
  apply prime_of_checked 74359341737 3 [2,2,2,113,2879,28571] (by decide +kernel)
  · exact @power_one 74359341737 3 (74359341737-1) [false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 74359341737)^((74359341737-1)/2) ≠ 1 :=
      @power_ne_one 74359341737 3 ((74359341737-1)/2) [false,false,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (3 : ZMod 74359341737)^((74359341737-1)/113) ≠ 1 :=
      @power_ne_one 74359341737 3 ((74359341737-1)/113) [false,false,false,true,false,true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2879 : (3 : ZMod 74359341737)^((74359341737-1)/2879) ≠ 1 :=
      @power_ne_one 74359341737 3 ((74359341737-1)/2879) [false,false,false,true,true,false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h28571 : (3 : ZMod 74359341737)^((74359341737-1)/28571) ≠ 1 :=
      @power_ne_one 74359341737 3 ((74359341737-1)/28571) [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime113,h113,prime2879,h2879,prime28571,h28571,True.intro⟩

theorem prime81316860217 : Nat.Prime 81316860217 := by
  apply prime_of_checked 81316860217 5 [2,2,2,3,73,113,410741] (by decide +kernel)
  · exact @power_one 81316860217 5 (81316860217-1) [false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 81316860217)^((81316860217-1)/2) ≠ 1 :=
      @power_ne_one 81316860217 5 ((81316860217-1)/2) [false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 81316860217)^((81316860217-1)/3) ≠ 1 :=
      @power_ne_one 81316860217 5 ((81316860217-1)/3) [false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 81316860217)^((81316860217-1)/73) ≠ 1 :=
      @power_ne_one 81316860217 5 ((81316860217-1)/73) [false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 81316860217)^((81316860217-1)/113) ≠ 1 :=
      @power_ne_one 81316860217 5 ((81316860217-1)/113) [false,false,false,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h410741 : (5 : ZMod 81316860217)^((81316860217-1)/410741) ≠ 1 :=
      @power_ne_one 81316860217 5 ((81316860217-1)/410741) [false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime73,h73,prime113,h113,prime410741,h410741,True.intro⟩

theorem prime86631931297 : Nat.Prime 86631931297 := by
  apply prime_of_checked 86631931297 5 [2,2,2,2,2,3,3,3,3,677,49369] (by decide +kernel)
  · exact @power_one 86631931297 5 (86631931297-1) [false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 86631931297)^((86631931297-1)/2) ≠ 1 :=
      @power_ne_one 86631931297 5 ((86631931297-1)/2) [false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 86631931297)^((86631931297-1)/3) ≠ 1 :=
      @power_ne_one 86631931297 5 ((86631931297-1)/3) [false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h677 : (5 : ZMod 86631931297)^((86631931297-1)/677) ≠ 1 :=
      @power_ne_one 86631931297 5 ((86631931297-1)/677) [false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h49369 : (5 : ZMod 86631931297)^((86631931297-1)/49369) ≠ 1 :=
      @power_ne_one 86631931297 5 ((86631931297-1)/49369) [false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime677,h677,prime49369,h49369,True.intro⟩

theorem prime86944636657 : Nat.Prime 86944636657 := by
  apply prime_of_checked 86944636657 5 [2,2,2,2,3,3,3,3,1867,35933] (by decide +kernel)
  · exact @power_one 86944636657 5 (86944636657-1) [false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 86944636657)^((86944636657-1)/2) ≠ 1 :=
      @power_ne_one 86944636657 5 ((86944636657-1)/2) [false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 86944636657)^((86944636657-1)/3) ≠ 1 :=
      @power_ne_one 86944636657 5 ((86944636657-1)/3) [false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1867 : (5 : ZMod 86944636657)^((86944636657-1)/1867) ≠ 1 :=
      @power_ne_one 86944636657 5 ((86944636657-1)/1867) [false,false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h35933 : (5 : ZMod 86944636657)^((86944636657-1)/35933) ≠ 1 :=
      @power_ne_one 86944636657 5 ((86944636657-1)/35933) [false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime1867,h1867,prime35933,h35933,True.intro⟩

theorem prime86945556553 : Nat.Prime 86945556553 := by
  apply prime_of_checked 86945556553 5 [2,2,2,3,113,271,281,421] (by decide +kernel)
  · exact @power_one 86945556553 5 (86945556553-1) [false,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 86945556553)^((86945556553-1)/2) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/2) [false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 86945556553)^((86945556553-1)/3) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/3) [false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 86945556553)^((86945556553-1)/113) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/113) [false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (5 : ZMod 86945556553)^((86945556553-1)/271) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/271) [false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (5 : ZMod 86945556553)^((86945556553-1)/281) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/281) [false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (5 : ZMod 86945556553)^((86945556553-1)/421) ≠ 1 :=
      @power_ne_one 86945556553 5 ((86945556553-1)/421) [false,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime113,h113,prime271,h271,prime281,h281,prime421,h421,True.intro⟩

theorem prime86945602921 : Nat.Prime 86945602921 := by
  apply prime_of_checked 86945602921 17 [2,2,2,3,5,11,37,983,1811] (by decide +kernel)
  · exact @power_one 86945602921 17 (86945602921-1) [false,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 86945602921)^((86945602921-1)/2) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/2) [false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 86945602921)^((86945602921-1)/3) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/3) [false,false,false,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 86945602921)^((86945602921-1)/5) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/5) [false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 86945602921)^((86945602921-1)/11) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/11) [false,false,false,true,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (17 : ZMod 86945602921)^((86945602921-1)/37) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/37) [false,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h983 : (17 : ZMod 86945602921)^((86945602921-1)/983) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/983) [false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1811 : (17 : ZMod 86945602921)^((86945602921-1)/1811) ≠ 1 :=
      @power_ne_one 86945602921 17 ((86945602921-1)/1811) [false,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime37,h37,prime983,h983,prime1811,h1811,True.intro⟩

theorem prime86945610673 : Nat.Prime 86945610673 := by
  apply prime_of_checked 86945610673 5 [2,2,2,2,3,3,397,1520879] (by decide +kernel)
  · exact @power_one 86945610673 5 (86945610673-1) [false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 86945610673)^((86945610673-1)/2) ≠ 1 :=
      @power_ne_one 86945610673 5 ((86945610673-1)/2) [false,false,false,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 86945610673)^((86945610673-1)/3) ≠ 1 :=
      @power_ne_one 86945610673 5 ((86945610673-1)/3) [false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (5 : ZMod 86945610673)^((86945610673-1)/397) ≠ 1 :=
      @power_ne_one 86945610673 5 ((86945610673-1)/397) [false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1520879 : (5 : ZMod 86945610673)^((86945610673-1)/1520879) ≠ 1 :=
      @power_ne_one 86945610673 5 ((86945610673-1)/1520879) [false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime397,h397,prime1520879,h1520879,True.intro⟩

theorem prime86945610793 : Nat.Prime 86945610793 := by
  apply prime_of_checked 86945610793 7 [2,2,2,3,113,32059591] (by decide +kernel)
  · exact @power_one 86945610793 7 (86945610793-1) [false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 86945610793)^((86945610793-1)/2) ≠ 1 :=
      @power_ne_one 86945610793 7 ((86945610793-1)/2) [false,false,true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 86945610793)^((86945610793-1)/3) ≠ 1 :=
      @power_ne_one 86945610793 7 ((86945610793-1)/3) [false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (7 : ZMod 86945610793)^((86945610793-1)/113) ≠ 1 :=
      @power_ne_one 86945610793 7 ((86945610793-1)/113) [false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h32059591 : (7 : ZMod 86945610793)^((86945610793-1)/32059591) ≠ 1 :=
      @power_ne_one 86945610793 7 ((86945610793-1)/32059591) [false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime113,h113,prime32059591,h32059591,True.intro⟩

theorem prime86945610833 : Nat.Prime 86945610833 := by
  apply prime_of_checked 86945610833 3 [2,2,2,2,17,101,103,30727] (by decide +kernel)
  · exact @power_one 86945610833 3 (86945610833-1) [false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 86945610833)^((86945610833-1)/2) ≠ 1 :=
      @power_ne_one 86945610833 3 ((86945610833-1)/2) [false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 86945610833)^((86945610833-1)/17) ≠ 1 :=
      @power_ne_one 86945610833 3 ((86945610833-1)/17) [false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 86945610833)^((86945610833-1)/101) ≠ 1 :=
      @power_ne_one 86945610833 3 ((86945610833-1)/101) [false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 86945610833)^((86945610833-1)/103) ≠ 1 :=
      @power_ne_one 86945610833 3 ((86945610833-1)/103) [false,false,false,false,true,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h30727 : (3 : ZMod 86945610833)^((86945610833-1)/30727) ≠ 1 :=
      @power_ne_one 86945610833 3 ((86945610833-1)/30727) [false,false,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime101,h101,prime103,h103,prime30727,h30727,True.intro⟩

theorem prime86945610841 : Nat.Prime 86945610841 := by
  apply prime_of_checked 86945610841 13 [2,2,2,3,5,11,83,347,2287] (by decide +kernel)
  · exact @power_one 86945610841 13 (86945610841-1) [false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 86945610841)^((86945610841-1)/2) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/2) [false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 86945610841)^((86945610841-1)/3) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/3) [false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 86945610841)^((86945610841-1)/5) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/5) [false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 86945610841)^((86945610841-1)/11) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/11) [false,false,false,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (13 : ZMod 86945610841)^((86945610841-1)/83) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/83) [false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h347 : (13 : ZMod 86945610841)^((86945610841-1)/347) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/347) [false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2287 : (13 : ZMod 86945610841)^((86945610841-1)/2287) ≠ 1 :=
      @power_ne_one 86945610841 13 ((86945610841-1)/2287) [false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime83,h83,prime347,h347,prime2287,h2287,True.intro⟩

theorem prime92574360833 : Nat.Prime 92574360833 := by
  apply prime_of_checked 92574360833 3 [2,2,2,2,2,2,2,2,163,2218519] (by decide +kernel)
  · exact @power_one 92574360833 3 (92574360833-1) [false,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 92574360833)^((92574360833-1)/2) ≠ 1 :=
      @power_ne_one 92574360833 3 ((92574360833-1)/2) [false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (3 : ZMod 92574360833)^((92574360833-1)/163) ≠ 1 :=
      @power_ne_one 92574360833 3 ((92574360833-1)/163) [false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2218519 : (3 : ZMod 92574360833)^((92574360833-1)/2218519) ≠ 1 :=
      @power_ne_one 92574360833 3 ((92574360833-1)/2218519) [false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime163,h163,prime2218519,h2218519,True.intro⟩

theorem prime94724332139 : Nat.Prime 94724332139 := by
  apply prime_of_checked 94724332139 2 [2,113,419134213] (by decide +kernel)
  · exact @power_one 94724332139 2 (94724332139-1) [false,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 94724332139)^((94724332139-1)/2) ≠ 1 :=
      @power_ne_one 94724332139 2 ((94724332139-1)/2) [true,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 94724332139)^((94724332139-1)/113) ≠ 1 :=
      @power_ne_one 94724332139 2 ((94724332139-1)/113) [false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h419134213 : (2 : ZMod 94724332139)^((94724332139-1)/419134213) ≠ 1 :=
      @power_ne_one 94724332139 2 ((94724332139-1)/419134213) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime113,h113,prime419134213,h419134213,True.intro⟩

theorem prime99525202787 : Nat.Prime 99525202787 := by
  apply prime_of_checked 99525202787 2 [2,49762601393] (by decide +kernel)
  · exact @power_one 99525202787 2 (99525202787-1) [false,true,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99525202787)^((99525202787-1)/2) ≠ 1 :=
      @power_ne_one 99525202787 2 ((99525202787-1)/2) [true,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49762601393 : (2 : ZMod 99525202787)^((99525202787-1)/49762601393) ≠ 1 :=
      @power_ne_one 99525202787 2 ((99525202787-1)/49762601393) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime49762601393,h49762601393,True.intro⟩

end A154258.ThreePrime327583
