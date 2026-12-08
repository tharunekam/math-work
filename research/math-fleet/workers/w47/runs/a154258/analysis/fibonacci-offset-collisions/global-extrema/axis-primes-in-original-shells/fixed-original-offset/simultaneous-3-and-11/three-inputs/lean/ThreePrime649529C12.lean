import Mathlib
import ThreePrime649529C11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime419737912709 : Nat.Prime 419737912709 := by
  apply prime_of_checked 419737912709 2 [2,2,31,3384983167] (by decide +kernel)
  · exact @power_one 419737912709 2 (419737912709-1) [false,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 419737912709)^((419737912709-1)/2) ≠ 1 :=
      @power_ne_one 419737912709 2 ((419737912709-1)/2) [false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 419737912709)^((419737912709-1)/31) ≠ 1 :=
      @power_ne_one 419737912709 2 ((419737912709-1)/31) [false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3384983167 : (2 : ZMod 419737912709)^((419737912709-1)/3384983167) ≠ 1 :=
      @power_ne_one 419737912709 2 ((419737912709-1)/3384983167) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime31,h31,prime3384983167,h3384983167,True.intro⟩

theorem prime419737930187 : Nat.Prime 419737930187 := by
  apply prime_of_checked 419737930187 2 [2,3733,56219921] (by decide +kernel)
  · exact @power_one 419737930187 2 (419737930187-1) [false,true,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 419737930187)^((419737930187-1)/2) ≠ 1 :=
      @power_ne_one 419737930187 2 ((419737930187-1)/2) [true,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3733 : (2 : ZMod 419737930187)^((419737930187-1)/3733) ≠ 1 :=
      @power_ne_one 419737930187 2 ((419737930187-1)/3733) [false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h56219921 : (2 : ZMod 419737930187)^((419737930187-1)/56219921) ≠ 1 :=
      @power_ne_one 419737930187 2 ((419737930187-1)/56219921) [false,true,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3733,h3733,prime56219921,h56219921,True.intro⟩

theorem prime419737930439 : Nat.Prime 419737930439 := by
  apply prime_of_checked 419737930439 7 [2,209868965219] (by decide +kernel)
  · exact @power_one 419737930439 7 (419737930439-1) [false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 419737930439)^((419737930439-1)/2) ≠ 1 :=
      @power_ne_one 419737930439 7 ((419737930439-1)/2) [true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h209868965219 : (7 : ZMod 419737930439)^((419737930439-1)/209868965219) ≠ 1 :=
      @power_ne_one 419737930439 7 ((419737930439-1)/209868965219) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime209868965219,h209868965219,True.intro⟩

theorem prime419737930441 : Nat.Prime 419737930441 := by
  apply prime_of_checked 419737930441 13 [2,2,2,3,5,31,31,79,46073] (by decide +kernel)
  · exact @power_one 419737930441 13 (419737930441-1) [false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 419737930441)^((419737930441-1)/2) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/2) [false,false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 419737930441)^((419737930441-1)/3) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/3) [false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 419737930441)^((419737930441-1)/5) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/5) [false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (13 : ZMod 419737930441)^((419737930441-1)/31) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/31) [false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (13 : ZMod 419737930441)^((419737930441-1)/79) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/79) [false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h46073 : (13 : ZMod 419737930441)^((419737930441-1)/46073) ≠ 1 :=
      @power_ne_one 419737930441 13 ((419737930441-1)/46073) [false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime31,h31,prime31,h31,prime79,h79,prime46073,h46073,True.intro⟩

theorem prime420051589229 : Nat.Prime 420051589229 := by
  apply prime_of_checked 420051589229 2 [2,2,14813,7089239] (by decide +kernel)
  · exact @power_one 420051589229 2 (420051589229-1) [false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 420051589229)^((420051589229-1)/2) ≠ 1 :=
      @power_ne_one 420051589229 2 ((420051589229-1)/2) [false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14813 : (2 : ZMod 420051589229)^((420051589229-1)/14813) ≠ 1 :=
      @power_ne_one 420051589229 2 ((420051589229-1)/14813) [false,false,true,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7089239 : (2 : ZMod 420051589229)^((420051589229-1)/7089239) ≠ 1 :=
      @power_ne_one 420051589229 2 ((420051589229-1)/7089239) [false,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime14813,h14813,prime7089239,h7089239,True.intro⟩

theorem prime420752044529 : Nat.Prime 420752044529 := by
  apply prime_of_checked 420752044529 3 [2,2,2,2,26297002783] (by decide +kernel)
  · exact @power_one 420752044529 3 (420752044529-1) [false,false,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 420752044529)^((420752044529-1)/2) ≠ 1 :=
      @power_ne_one 420752044529 3 ((420752044529-1)/2) [false,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26297002783 : (3 : ZMod 420752044529)^((420752044529-1)/26297002783) ≠ 1 :=
      @power_ne_one 420752044529 3 ((420752044529-1)/26297002783) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime26297002783,h26297002783,True.intro⟩

theorem prime420753015649 : Nat.Prime 420753015649 := by
  apply prime_of_checked 420753015649 13 [2,2,2,2,2,3,3,3,7,23,3024737] (by decide +kernel)
  · exact @power_one 420753015649 13 (420753015649-1) [false,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 420753015649)^((420753015649-1)/2) ≠ 1 :=
      @power_ne_one 420753015649 13 ((420753015649-1)/2) [false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 420753015649)^((420753015649-1)/3) ≠ 1 :=
      @power_ne_one 420753015649 13 ((420753015649-1)/3) [false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 420753015649)^((420753015649-1)/7) ≠ 1 :=
      @power_ne_one 420753015649 13 ((420753015649-1)/7) [false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 420753015649)^((420753015649-1)/23) ≠ 1 :=
      @power_ne_one 420753015649 13 ((420753015649-1)/23) [false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3024737 : (13 : ZMod 420753015649)^((420753015649-1)/3024737) ≠ 1 :=
      @power_ne_one 420753015649 13 ((420753015649-1)/3024737) [false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime23,h23,prime3024737,h3024737,True.intro⟩

theorem prime420798783907 : Nat.Prime 420798783907 := by
  apply prime_of_checked 420798783907 2 [2,3,3,23377710217] (by decide +kernel)
  · exact @power_one 420798783907 2 (420798783907-1) [false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 420798783907)^((420798783907-1)/2) ≠ 1 :=
      @power_ne_one 420798783907 2 ((420798783907-1)/2) [true,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 420798783907)^((420798783907-1)/3) ≠ 1 :=
      @power_ne_one 420798783907 2 ((420798783907-1)/3) [false,true,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23377710217 : (2 : ZMod 420798783907)^((420798783907-1)/23377710217) ≠ 1 :=
      @power_ne_one 420798783907 2 ((420798783907-1)/23377710217) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime23377710217,h23377710217,True.intro⟩

theorem prime421066501777 : Nat.Prime 421066501777 := by
  apply prime_of_checked 421066501777 5 [2,2,2,2,3,3,29,4289,23509] (by decide +kernel)
  · exact @power_one 421066501777 5 (421066501777-1) [false,false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421066501777)^((421066501777-1)/2) ≠ 1 :=
      @power_ne_one 421066501777 5 ((421066501777-1)/2) [false,false,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421066501777)^((421066501777-1)/3) ≠ 1 :=
      @power_ne_one 421066501777 5 ((421066501777-1)/3) [false,false,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 421066501777)^((421066501777-1)/29) ≠ 1 :=
      @power_ne_one 421066501777 5 ((421066501777-1)/29) [false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4289 : (5 : ZMod 421066501777)^((421066501777-1)/4289) ≠ 1 :=
      @power_ne_one 421066501777 5 ((421066501777-1)/4289) [false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23509 : (5 : ZMod 421066501777)^((421066501777-1)/23509) ≠ 1 :=
      @power_ne_one 421066501777 5 ((421066501777-1)/23509) [false,false,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime29,h29,prime4289,h4289,prime23509,h23509,True.intro⟩

theorem prime421454427343 : Nat.Prime 421454427343 := by
  apply prime_of_checked 421454427343 5 [2,3,13,5403261889] (by decide +kernel)
  · exact @power_one 421454427343 5 (421454427343-1) [false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421454427343)^((421454427343-1)/2) ≠ 1 :=
      @power_ne_one 421454427343 5 ((421454427343-1)/2) [true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421454427343)^((421454427343-1)/3) ≠ 1 :=
      @power_ne_one 421454427343 5 ((421454427343-1)/3) [false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 421454427343)^((421454427343-1)/13) ≠ 1 :=
      @power_ne_one 421454427343 5 ((421454427343-1)/13) [false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5403261889 : (5 : ZMod 421454427343)^((421454427343-1)/5403261889) ≠ 1 :=
      @power_ne_one 421454427343 5 ((421454427343-1)/5403261889) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime5403261889,h5403261889,True.intro⟩

theorem prime421454427367 : Nat.Prime 421454427367 := by
  apply prime_of_checked 421454427367 3 [2,3,7,10034629223] (by decide +kernel)
  · exact @power_one 421454427367 3 (421454427367-1) [false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421454427367)^((421454427367-1)/2) ≠ 1 :=
      @power_ne_one 421454427367 3 ((421454427367-1)/2) [true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421454427367)^((421454427367-1)/3) ≠ 1 :=
      @power_ne_one 421454427367 3 ((421454427367-1)/3) [false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 421454427367)^((421454427367-1)/7) ≠ 1 :=
      @power_ne_one 421454427367 3 ((421454427367-1)/7) [false,true,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10034629223 : (3 : ZMod 421454427367)^((421454427367-1)/10034629223) ≠ 1 :=
      @power_ne_one 421454427367 3 ((421454427367-1)/10034629223) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime10034629223,h10034629223,True.intro⟩

theorem prime421454427403 : Nat.Prime 421454427403 := by
  apply prime_of_checked 421454427403 3 [2,3,17,17,167,1455409] (by decide +kernel)
  · exact @power_one 421454427403 3 (421454427403-1) [false,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421454427403)^((421454427403-1)/2) ≠ 1 :=
      @power_ne_one 421454427403 3 ((421454427403-1)/2) [true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421454427403)^((421454427403-1)/3) ≠ 1 :=
      @power_ne_one 421454427403 3 ((421454427403-1)/3) [false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 421454427403)^((421454427403-1)/17) ≠ 1 :=
      @power_ne_one 421454427403 3 ((421454427403-1)/17) [false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (3 : ZMod 421454427403)^((421454427403-1)/167) ≠ 1 :=
      @power_ne_one 421454427403 3 ((421454427403-1)/167) [false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1455409 : (3 : ZMod 421454427403)^((421454427403-1)/1455409) ≠ 1 :=
      @power_ne_one 421454427403 3 ((421454427403-1)/1455409) [false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime17,h17,prime167,h167,prime1455409,h1455409,True.intro⟩

theorem prime421574239763 : Nat.Prime 421574239763 := by
  apply prime_of_checked 421574239763 2 [2,13,107,659,229949] (by decide +kernel)
  · exact @power_one 421574239763 2 (421574239763-1) [false,true,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421574239763)^((421574239763-1)/2) ≠ 1 :=
      @power_ne_one 421574239763 2 ((421574239763-1)/2) [true,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 421574239763)^((421574239763-1)/13) ≠ 1 :=
      @power_ne_one 421574239763 2 ((421574239763-1)/13) [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 421574239763)^((421574239763-1)/107) ≠ 1 :=
      @power_ne_one 421574239763 2 ((421574239763-1)/107) [false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h659 : (2 : ZMod 421574239763)^((421574239763-1)/659) ≠ 1 :=
      @power_ne_one 421574239763 2 ((421574239763-1)/659) [false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229949 : (2 : ZMod 421574239763)^((421574239763-1)/229949) ≠ 1 :=
      @power_ne_one 421574239763 2 ((421574239763-1)/229949) [false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime107,h107,prime659,h659,prime229949,h229949,True.intro⟩

theorem prime421619865419 : Nat.Prime 421619865419 := by
  apply prime_of_checked 421619865419 2 [2,17,107,283,409517] (by decide +kernel)
  · exact @power_one 421619865419 2 (421619865419-1) [false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421619865419)^((421619865419-1)/2) ≠ 1 :=
      @power_ne_one 421619865419 2 ((421619865419-1)/2) [true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 421619865419)^((421619865419-1)/17) ≠ 1 :=
      @power_ne_one 421619865419 2 ((421619865419-1)/17) [false,true,false,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 421619865419)^((421619865419-1)/107) ≠ 1 :=
      @power_ne_one 421619865419 2 ((421619865419-1)/107) [false,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h283 : (2 : ZMod 421619865419)^((421619865419-1)/283) ≠ 1 :=
      @power_ne_one 421619865419 2 ((421619865419-1)/283) [false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h409517 : (2 : ZMod 421619865419)^((421619865419-1)/409517) ≠ 1 :=
      @power_ne_one 421619865419 2 ((421619865419-1)/409517) [false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime107,h107,prime283,h283,prime409517,h409517,True.intro⟩

theorem prime421620004523 : Nat.Prime 421620004523 := by
  apply prime_of_checked 421620004523 2 [2,210810002261] (by decide +kernel)
  · exact @power_one 421620004523 2 (421620004523-1) [false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421620004523)^((421620004523-1)/2) ≠ 1 :=
      @power_ne_one 421620004523 2 ((421620004523-1)/2) [true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h210810002261 : (2 : ZMod 421620004523)^((421620004523-1)/210810002261) ≠ 1 :=
      @power_ne_one 421620004523 2 ((421620004523-1)/210810002261) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime210810002261,h210810002261,True.intro⟩

theorem prime421620007531 : Nat.Prime 421620007531 := by
  apply prime_of_checked 421620007531 7 [2,3,5,277,50736463] (by decide +kernel)
  · exact @power_one 421620007531 7 (421620007531-1) [false,true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 421620007531)^((421620007531-1)/2) ≠ 1 :=
      @power_ne_one 421620007531 7 ((421620007531-1)/2) [true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 421620007531)^((421620007531-1)/3) ≠ 1 :=
      @power_ne_one 421620007531 7 ((421620007531-1)/3) [false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 421620007531)^((421620007531-1)/5) ≠ 1 :=
      @power_ne_one 421620007531 7 ((421620007531-1)/5) [false,true,false,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (7 : ZMod 421620007531)^((421620007531-1)/277) ≠ 1 :=
      @power_ne_one 421620007531 7 ((421620007531-1)/277) [false,true,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h50736463 : (7 : ZMod 421620007531)^((421620007531-1)/50736463) ≠ 1 :=
      @power_ne_one 421620007531 7 ((421620007531-1)/50736463) [false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime277,h277,prime50736463,h50736463,True.intro⟩

theorem prime421767985543 : Nat.Prime 421767985543 := by
  apply prime_of_checked 421767985543 5 [2,3,577,7193,16937] (by decide +kernel)
  · exact @power_one 421767985543 5 (421767985543-1) [false,true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421767985543)^((421767985543-1)/2) ≠ 1 :=
      @power_ne_one 421767985543 5 ((421767985543-1)/2) [true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421767985543)^((421767985543-1)/3) ≠ 1 :=
      @power_ne_one 421767985543 5 ((421767985543-1)/3) [false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h577 : (5 : ZMod 421767985543)^((421767985543-1)/577) ≠ 1 :=
      @power_ne_one 421767985543 5 ((421767985543-1)/577) [false,true,true,false,false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7193 : (5 : ZMod 421767985543)^((421767985543-1)/7193) ≠ 1 :=
      @power_ne_one 421767985543 5 ((421767985543-1)/7193) [false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16937 : (5 : ZMod 421767985543)^((421767985543-1)/16937) ≠ 1 :=
      @power_ne_one 421767985543 5 ((421767985543-1)/16937) [false,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime577,h577,prime7193,h7193,prime16937,h16937,True.intro⟩

theorem prime421768031903 : Nat.Prime 421768031903 := by
  apply prime_of_checked 421768031903 5 [2,7,29,1038837517] (by decide +kernel)
  · exact @power_one 421768031903 5 (421768031903-1) [false,true,true,true,true,false,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421768031903)^((421768031903-1)/2) ≠ 1 :=
      @power_ne_one 421768031903 5 ((421768031903-1)/2) [true,true,true,true,false,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 421768031903)^((421768031903-1)/7) ≠ 1 :=
      @power_ne_one 421768031903 5 ((421768031903-1)/7) [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 421768031903)^((421768031903-1)/29) ≠ 1 :=
      @power_ne_one 421768031903 5 ((421768031903-1)/29) [false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1038837517 : (5 : ZMod 421768031903)^((421768031903-1)/1038837517) ≠ 1 :=
      @power_ne_one 421768031903 5 ((421768031903-1)/1038837517) [false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime29,h29,prime1038837517,h1038837517,True.intro⟩

theorem prime421768106939 : Nat.Prime 421768106939 := by
  apply prime_of_checked 421768106939 2 [2,59,271,13189321] (by decide +kernel)
  · exact @power_one 421768106939 2 (421768106939-1) [false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421768106939)^((421768106939-1)/2) ≠ 1 :=
      @power_ne_one 421768106939 2 ((421768106939-1)/2) [true,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 421768106939)^((421768106939-1)/59) ≠ 1 :=
      @power_ne_one 421768106939 2 ((421768106939-1)/59) [false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 421768106939)^((421768106939-1)/271) ≠ 1 :=
      @power_ne_one 421768106939 2 ((421768106939-1)/271) [false,true,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13189321 : (2 : ZMod 421768106939)^((421768106939-1)/13189321) ≠ 1 :=
      @power_ne_one 421768106939 2 ((421768106939-1)/13189321) [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime59,h59,prime271,h271,prime13189321,h13189321,True.intro⟩

theorem prime421785215597 : Nat.Prime 421785215597 := by
  apply prime_of_checked 421785215597 2 [2,2,4391,24014189] (by decide +kernel)
  · exact @power_one 421785215597 2 (421785215597-1) [false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421785215597)^((421785215597-1)/2) ≠ 1 :=
      @power_ne_one 421785215597 2 ((421785215597-1)/2) [false,true,true,false,true,true,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4391 : (2 : ZMod 421785215597)^((421785215597-1)/4391) ≠ 1 :=
      @power_ne_one 421785215597 2 ((421785215597-1)/4391) [false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24014189 : (2 : ZMod 421785215597)^((421785215597-1)/24014189) ≠ 1 :=
      @power_ne_one 421785215597 2 ((421785215597-1)/24014189) [false,false,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime4391,h4391,prime24014189,h24014189,True.intro⟩

theorem prime421822125449 : Nat.Prime 421822125449 := by
  apply prime_of_checked 421822125449 3 [2,2,2,52727765681] (by decide +kernel)
  · exact @power_one 421822125449 3 (421822125449-1) [false,false,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421822125449)^((421822125449-1)/2) ≠ 1 :=
      @power_ne_one 421822125449 3 ((421822125449-1)/2) [false,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h52727765681 : (3 : ZMod 421822125449)^((421822125449-1)/52727765681) ≠ 1 :=
      @power_ne_one 421822125449 3 ((421822125449-1)/52727765681) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime52727765681,h52727765681,True.intro⟩

theorem prime421842154043 : Nat.Prime 421842154043 := by
  apply prime_of_checked 421842154043 2 [2,97,173,12569041] (by decide +kernel)
  · exact @power_one 421842154043 2 (421842154043-1) [false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421842154043)^((421842154043-1)/2) ≠ 1 :=
      @power_ne_one 421842154043 2 ((421842154043-1)/2) [true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 421842154043)^((421842154043-1)/97) ≠ 1 :=
      @power_ne_one 421842154043 2 ((421842154043-1)/97) [false,true,false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 421842154043)^((421842154043-1)/173) ≠ 1 :=
      @power_ne_one 421842154043 2 ((421842154043-1)/173) [false,true,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12569041 : (2 : ZMod 421842154043)^((421842154043-1)/12569041) ≠ 1 :=
      @power_ne_one 421842154043 2 ((421842154043-1)/12569041) [false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime97,h97,prime173,h173,prime12569041,h12569041,True.intro⟩

theorem prime421842156017 : Nat.Prime 421842156017 := by
  apply prime_of_checked 421842156017 3 [2,2,2,2,353,6761,11047] (by decide +kernel)
  · exact @power_one 421842156017 3 (421842156017-1) [false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421842156017)^((421842156017-1)/2) ≠ 1 :=
      @power_ne_one 421842156017 3 ((421842156017-1)/2) [false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h353 : (3 : ZMod 421842156017)^((421842156017-1)/353) ≠ 1 :=
      @power_ne_one 421842156017 3 ((421842156017-1)/353) [false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6761 : (3 : ZMod 421842156017)^((421842156017-1)/6761) ≠ 1 :=
      @power_ne_one 421842156017 3 ((421842156017-1)/6761) [false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11047 : (3 : ZMod 421842156017)^((421842156017-1)/11047) ≠ 1 :=
      @power_ne_one 421842156017 3 ((421842156017-1)/11047) [false,false,false,false,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime353,h353,prime6761,h6761,prime11047,h11047,True.intro⟩

theorem prime421842156499 : Nat.Prime 421842156499 := by
  apply prime_of_checked 421842156499 3 [2,3,3,3,3,7,7,23,191,12097] (by decide +kernel)
  · exact @power_one 421842156499 3 (421842156499-1) [false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421842156499)^((421842156499-1)/2) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/2) [true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421842156499)^((421842156499-1)/3) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/3) [false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 421842156499)^((421842156499-1)/7) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/7) [false,true,true,true,true,false,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 421842156499)^((421842156499-1)/23) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/23) [false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (3 : ZMod 421842156499)^((421842156499-1)/191) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/191) [false,true,true,true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12097 : (3 : ZMod 421842156499)^((421842156499-1)/12097) ≠ 1 :=
      @power_ne_one 421842156499 3 ((421842156499-1)/12097) [false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime23,h23,prime191,h191,prime12097,h12097,True.intro⟩

theorem prime421842156643 : Nat.Prime 421842156643 := by
  apply prime_of_checked 421842156643 3 [2,3,3,9949,2355581] (by decide +kernel)
  · exact @power_one 421842156643 3 (421842156643-1) [false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421842156643)^((421842156643-1)/2) ≠ 1 :=
      @power_ne_one 421842156643 3 ((421842156643-1)/2) [true,false,false,false,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421842156643)^((421842156643-1)/3) ≠ 1 :=
      @power_ne_one 421842156643 3 ((421842156643-1)/3) [false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9949 : (3 : ZMod 421842156643)^((421842156643-1)/9949) ≠ 1 :=
      @power_ne_one 421842156643 3 ((421842156643-1)/9949) [false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2355581 : (3 : ZMod 421842156643)^((421842156643-1)/2355581) ≠ 1 :=
      @power_ne_one 421842156643 3 ((421842156643-1)/2355581) [false,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime9949,h9949,prime2355581,h2355581,True.intro⟩

theorem prime421848812947 : Nat.Prime 421848812947 := by
  apply prime_of_checked 421848812947 2 [2,3,11,11,13217,43963] (by decide +kernel)
  · exact @power_one 421848812947 2 (421848812947-1) [false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421848812947)^((421848812947-1)/2) ≠ 1 :=
      @power_ne_one 421848812947 2 ((421848812947-1)/2) [true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421848812947)^((421848812947-1)/3) ≠ 1 :=
      @power_ne_one 421848812947 2 ((421848812947-1)/3) [false,true,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 421848812947)^((421848812947-1)/11) ≠ 1 :=
      @power_ne_one 421848812947 2 ((421848812947-1)/11) [false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13217 : (2 : ZMod 421848812947)^((421848812947-1)/13217) ≠ 1 :=
      @power_ne_one 421848812947 2 ((421848812947-1)/13217) [false,true,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43963 : (2 : ZMod 421848812947)^((421848812947-1)/43963) ≠ 1 :=
      @power_ne_one 421848812947 2 ((421848812947-1)/43963) [false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime11,h11,prime13217,h13217,prime43963,h43963,True.intro⟩

theorem prime421848833611 : Nat.Prime 421848833611 := by
  apply prime_of_checked 421848833611 2 [2,3,5,19,740085673] (by decide +kernel)
  · exact @power_one 421848833611 2 (421848833611-1) [false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421848833611)^((421848833611-1)/2) ≠ 1 :=
      @power_ne_one 421848833611 2 ((421848833611-1)/2) [true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421848833611)^((421848833611-1)/3) ≠ 1 :=
      @power_ne_one 421848833611 2 ((421848833611-1)/3) [false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 421848833611)^((421848833611-1)/5) ≠ 1 :=
      @power_ne_one 421848833611 2 ((421848833611-1)/5) [false,true,false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 421848833611)^((421848833611-1)/19) ≠ 1 :=
      @power_ne_one 421848833611 2 ((421848833611-1)/19) [false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h740085673 : (2 : ZMod 421848833611)^((421848833611-1)/740085673) ≠ 1 :=
      @power_ne_one 421848833611 2 ((421848833611-1)/740085673) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime19,h19,prime740085673,h740085673,True.intro⟩

theorem prime421848833671 : Nat.Prime 421848833671 := by
  apply prime_of_checked 421848833671 3 [2,3,3,5,11,426109933] (by decide +kernel)
  · exact @power_one 421848833671 3 (421848833671-1) [false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421848833671)^((421848833671-1)/2) ≠ 1 :=
      @power_ne_one 421848833671 3 ((421848833671-1)/2) [true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421848833671)^((421848833671-1)/3) ≠ 1 :=
      @power_ne_one 421848833671 3 ((421848833671-1)/3) [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 421848833671)^((421848833671-1)/5) ≠ 1 :=
      @power_ne_one 421848833671 3 ((421848833671-1)/5) [false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 421848833671)^((421848833671-1)/11) ≠ 1 :=
      @power_ne_one 421848833671 3 ((421848833671-1)/11) [false,true,false,false,true,false,true,false,true,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h426109933 : (3 : ZMod 421848833671)^((421848833671-1)/426109933) ≠ 1 :=
      @power_ne_one 421848833671 3 ((421848833671-1)/426109933) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime11,h11,prime426109933,h426109933,True.intro⟩

theorem prime421863743291 : Nat.Prime 421863743291 := by
  apply prime_of_checked 421863743291 2 [2,5,11,19,201848681] (by decide +kernel)
  · exact @power_one 421863743291 2 (421863743291-1) [false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421863743291)^((421863743291-1)/2) ≠ 1 :=
      @power_ne_one 421863743291 2 ((421863743291-1)/2) [true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 421863743291)^((421863743291-1)/5) ≠ 1 :=
      @power_ne_one 421863743291 2 ((421863743291-1)/5) [false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 421863743291)^((421863743291-1)/11) ≠ 1 :=
      @power_ne_one 421863743291 2 ((421863743291-1)/11) [false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 421863743291)^((421863743291-1)/19) ≠ 1 :=
      @power_ne_one 421863743291 2 ((421863743291-1)/19) [false,true,true,true,true,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h201848681 : (2 : ZMod 421863743291)^((421863743291-1)/201848681) ≠ 1 :=
      @power_ne_one 421863743291 2 ((421863743291-1)/201848681) [false,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime19,h19,prime201848681,h201848681,True.intro⟩

theorem prime421870394723 : Nat.Prime 421870394723 := by
  apply prime_of_checked 421870394723 2 [2,7,439,1759,39023] (by decide +kernel)
  · exact @power_one 421870394723 2 (421870394723-1) [false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421870394723)^((421870394723-1)/2) ≠ 1 :=
      @power_ne_one 421870394723 2 ((421870394723-1)/2) [true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421870394723)^((421870394723-1)/7) ≠ 1 :=
      @power_ne_one 421870394723 2 ((421870394723-1)/7) [false,true,true,true,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (2 : ZMod 421870394723)^((421870394723-1)/439) ≠ 1 :=
      @power_ne_one 421870394723 2 ((421870394723-1)/439) [false,true,true,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1759 : (2 : ZMod 421870394723)^((421870394723-1)/1759) ≠ 1 :=
      @power_ne_one 421870394723 2 ((421870394723-1)/1759) [false,true,true,true,true,false,true,true,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h39023 : (2 : ZMod 421870394723)^((421870394723-1)/39023) ≠ 1 :=
      @power_ne_one 421870394723 2 ((421870394723-1)/39023) [false,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime439,h439,prime1759,h1759,prime39023,h39023,True.intro⟩

theorem prime421872991499 : Nat.Prime 421872991499 := by
  apply prime_of_checked 421872991499 6 [2,7,30133785107] (by decide +kernel)
  · exact @power_one 421872991499 6 (421872991499-1) [false,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 421872991499)^((421872991499-1)/2) ≠ 1 :=
      @power_ne_one 421872991499 6 ((421872991499-1)/2) [true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 421872991499)^((421872991499-1)/7) ≠ 1 :=
      @power_ne_one 421872991499 6 ((421872991499-1)/7) [false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h30133785107 : (6 : ZMod 421872991499)^((421872991499-1)/30133785107) ≠ 1 :=
      @power_ne_one 421872991499 6 ((421872991499-1)/30133785107) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime30133785107,h30133785107,True.intro⟩

theorem prime421878694339 : Nat.Prime 421878694339 := by
  apply prime_of_checked 421878694339 2 [2,3,3,37,151,863,4861] (by decide +kernel)
  · exact @power_one 421878694339 2 (421878694339-1) [false,true,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421878694339)^((421878694339-1)/2) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/2) [true,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421878694339)^((421878694339-1)/3) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/3) [false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 421878694339)^((421878694339-1)/37) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/37) [false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 421878694339)^((421878694339-1)/151) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/151) [false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h863 : (2 : ZMod 421878694339)^((421878694339-1)/863) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/863) [false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4861 : (2 : ZMod 421878694339)^((421878694339-1)/4861) ≠ 1 :=
      @power_ne_one 421878694339 2 ((421878694339-1)/4861) [false,true,false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime37,h37,prime151,h151,prime863,h863,prime4861,h4861,True.intro⟩

theorem prime421881240607 : Nat.Prime 421881240607 := by
  apply prime_of_checked 421881240607 5 [2,3,7,43,4721,49481] (by decide +kernel)
  · exact @power_one 421881240607 5 (421881240607-1) [false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421881240607)^((421881240607-1)/2) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/2) [true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421881240607)^((421881240607-1)/3) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/3) [false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 421881240607)^((421881240607-1)/7) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/7) [false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 421881240607)^((421881240607-1)/43) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/43) [false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4721 : (5 : ZMod 421881240607)^((421881240607-1)/4721) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/4721) [false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49481 : (5 : ZMod 421881240607)^((421881240607-1)/49481) ≠ 1 :=
      @power_ne_one 421881240607 5 ((421881240607-1)/49481) [false,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime43,h43,prime4721,h4721,prime49481,h49481,True.intro⟩

theorem prime421884397289 : Nat.Prime 421884397289 := by
  apply prime_of_checked 421884397289 3 [2,2,2,126943,415427] (by decide +kernel)
  · exact @power_one 421884397289 3 (421884397289-1) [false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421884397289)^((421884397289-1)/2) ≠ 1 :=
      @power_ne_one 421884397289 3 ((421884397289-1)/2) [false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h126943 : (3 : ZMod 421884397289)^((421884397289-1)/126943) ≠ 1 :=
      @power_ne_one 421884397289 3 ((421884397289-1)/126943) [false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h415427 : (3 : ZMod 421884397289)^((421884397289-1)/415427) ≠ 1 :=
      @power_ne_one 421884397289 3 ((421884397289-1)/415427) [false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime126943,h126943,prime415427,h415427,True.intro⟩

theorem prime421885368859 : Nat.Prime 421885368859 := by
  apply prime_of_checked 421885368859 2 [2,3,179,227,1730471] (by decide +kernel)
  · exact @power_one 421885368859 2 (421885368859-1) [false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421885368859)^((421885368859-1)/2) ≠ 1 :=
      @power_ne_one 421885368859 2 ((421885368859-1)/2) [true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421885368859)^((421885368859-1)/3) ≠ 1 :=
      @power_ne_one 421885368859 2 ((421885368859-1)/3) [false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (2 : ZMod 421885368859)^((421885368859-1)/179) ≠ 1 :=
      @power_ne_one 421885368859 2 ((421885368859-1)/179) [false,true,true,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 421885368859)^((421885368859-1)/227) ≠ 1 :=
      @power_ne_one 421885368859 2 ((421885368859-1)/227) [false,true,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1730471 : (2 : ZMod 421885368859)^((421885368859-1)/1730471) ≠ 1 :=
      @power_ne_one 421885368859 2 ((421885368859-1)/1730471) [false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime179,h179,prime227,h227,prime1730471,h1730471,True.intro⟩

theorem prime421885370833 : Nat.Prime 421885370833 := by
  apply prime_of_checked 421885370833 5 [2,2,2,2,3,29,5407,56053] (by decide +kernel)
  · exact @power_one 421885370833 5 (421885370833-1) [false,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421885370833)^((421885370833-1)/2) ≠ 1 :=
      @power_ne_one 421885370833 5 ((421885370833-1)/2) [false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421885370833)^((421885370833-1)/3) ≠ 1 :=
      @power_ne_one 421885370833 5 ((421885370833-1)/3) [false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 421885370833)^((421885370833-1)/29) ≠ 1 :=
      @power_ne_one 421885370833 5 ((421885370833-1)/29) [false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5407 : (5 : ZMod 421885370833)^((421885370833-1)/5407) ≠ 1 :=
      @power_ne_one 421885370833 5 ((421885370833-1)/5407) [false,false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h56053 : (5 : ZMod 421885370833)^((421885370833-1)/56053) ≠ 1 :=
      @power_ne_one 421885370833 5 ((421885370833-1)/56053) [false,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime29,h29,prime5407,h5407,prime56053,h56053,True.intro⟩

theorem prime421885370849 : Nat.Prime 421885370849 := by
  apply prime_of_checked 421885370849 3 [2,2,2,2,2,1759,7495121] (by decide +kernel)
  · exact @power_one 421885370849 3 (421885370849-1) [false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421885370849)^((421885370849-1)/2) ≠ 1 :=
      @power_ne_one 421885370849 3 ((421885370849-1)/2) [false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1759 : (3 : ZMod 421885370849)^((421885370849-1)/1759) ≠ 1 :=
      @power_ne_one 421885370849 3 ((421885370849-1)/1759) [false,false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7495121 : (3 : ZMod 421885370849)^((421885370849-1)/7495121) ≠ 1 :=
      @power_ne_one 421885370849 3 ((421885370849-1)/7495121) [false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime1759,h1759,prime7495121,h7495121,True.intro⟩

theorem prime421886574427 : Nat.Prime 421886574427 := by
  apply prime_of_checked 421886574427 5 [2,3,70314429071] (by decide +kernel)
  · exact @power_one 421886574427 5 (421886574427-1) [false,true,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421886574427)^((421886574427-1)/2) ≠ 1 :=
      @power_ne_one 421886574427 5 ((421886574427-1)/2) [true,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421886574427)^((421886574427-1)/3) ≠ 1 :=
      @power_ne_one 421886574427 5 ((421886574427-1)/3) [false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h70314429071 : (5 : ZMod 421886574427)^((421886574427-1)/70314429071) ≠ 1 :=
      @power_ne_one 421886574427 5 ((421886574427-1)/70314429071) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime70314429071,h70314429071,True.intro⟩

theorem prime421886575519 : Nat.Prime 421886575519 := by
  apply prime_of_checked 421886575519 3 [2,3,70314429253] (by decide +kernel)
  · exact @power_one 421886575519 3 (421886575519-1) [false,true,true,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421886575519)^((421886575519-1)/2) ≠ 1 :=
      @power_ne_one 421886575519 3 ((421886575519-1)/2) [true,true,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421886575519)^((421886575519-1)/3) ≠ 1 :=
      @power_ne_one 421886575519 3 ((421886575519-1)/3) [false,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h70314429253 : (3 : ZMod 421886575519)^((421886575519-1)/70314429253) ≠ 1 :=
      @power_ne_one 421886575519 3 ((421886575519-1)/70314429253) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime70314429253,h70314429253,True.intro⟩

theorem prime421886936729 : Nat.Prime 421886936729 := by
  apply prime_of_checked 421886936729 3 [2,2,2,52735867091] (by decide +kernel)
  · exact @power_one 421886936729 3 (421886936729-1) [false,false,false,true,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421886936729)^((421886936729-1)/2) ≠ 1 :=
      @power_ne_one 421886936729 3 ((421886936729-1)/2) [false,false,true,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h52735867091 : (3 : ZMod 421886936729)^((421886936729-1)/52735867091) ≠ 1 :=
      @power_ne_one 421886936729 3 ((421886936729-1)/52735867091) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime52735867091,h52735867091,True.intro⟩

end A154258.ThreePrime649529
