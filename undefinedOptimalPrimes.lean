import Mathlib
import KernelPratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.OptimalPrimes

theorem p2 : Nat.Prime 2 := by norm_num1

theorem p3 : Nat.Prime 3 := by norm_num1

theorem p5 : Nat.Prime 5 := by norm_num1

theorem p7 : Nat.Prime 7 := by norm_num1

theorem p11 : Nat.Prime 11 := by norm_num1

theorem p13 : Nat.Prime 13 := by norm_num1

theorem p17 : Nat.Prime 17 := by norm_num1

theorem p23 : Nat.Prime 23 := by norm_num1

theorem p37 : Nat.Prime 37 := by norm_num1

theorem p43 : Nat.Prime 43 := by norm_num1

theorem p89 : Nat.Prime 89 := by norm_num1

theorem p641 : Nat.Prime 641 := by
  apply A154258.KernelPratt.prime_of_checked 641 3 [2,2,2,2,2,2,2,5] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 641 3 (641-1) [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 641) ^ ((641-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 641 3 ((641-1)/2) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 641) ^ ((641-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 641 3 ((641-1)/5) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p5,h5,True.intro⟩

theorem p2887 : Nat.Prime 2887 := by
  apply A154258.KernelPratt.prime_of_checked 2887 5 [2,3,13,37] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 2887 5 (2887-1) [false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2887) ^ ((2887-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2887 5 ((2887-1)/2) [true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2887) ^ ((2887-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2887 5 ((2887-1)/3) [false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2887) ^ ((2887-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2887 5 ((2887-1)/13) [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2887) ^ ((2887-1)/37) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 2887 5 ((2887-1)/37) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p13,h13,p37,h37,True.intro⟩

theorem p8011 : Nat.Prime 8011 := by
  apply A154258.KernelPratt.prime_of_checked 8011 14 [2,3,3,5,89] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 8011 14 (8011-1) [false,true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 8011) ^ ((8011-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8011 14 ((8011-1)/2) [true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 8011) ^ ((8011-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8011 14 ((8011-1)/3) [false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 8011) ^ ((8011-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8011 14 ((8011-1)/5) [false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (14 : ZMod 8011) ^ ((8011-1)/89) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 8011 14 ((8011-1)/89) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p5,h5,p89,h89,True.intro⟩

theorem p13873 : Nat.Prime 13873 := by
  apply A154258.KernelPratt.prime_of_checked 13873 5 [2,2,2,2,3,17,17] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 13873 5 (13873-1) [false,false,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13873) ^ ((13873-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13873 5 ((13873-1)/2) [false,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13873) ^ ((13873-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13873 5 ((13873-1)/3) [false,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 13873) ^ ((13873-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 13873 5 ((13873-1)/17) [false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p3,h3,p17,h17,p17,h17,True.intro⟩

theorem p257141 : Nat.Prime 257141 := by
  apply A154258.KernelPratt.prime_of_checked 257141 2 [2,2,5,13,23,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 257141 2 (257141-1) [false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 257141) ^ ((257141-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257141 2 ((257141-1)/2) [false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 257141) ^ ((257141-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257141 2 ((257141-1)/5) [false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 257141) ^ ((257141-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257141 2 ((257141-1)/13) [false,false,true,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 257141) ^ ((257141-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257141 2 ((257141-1)/23) [false,false,true,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 257141) ^ ((257141-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 257141 2 ((257141-1)/43) [false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p13,h13,p23,h23,p43,h43,True.intro⟩

theorem p27782149 : Nat.Prime 27782149 := by
  apply A154258.KernelPratt.prime_of_checked 27782149 7 [2,2,3,17,17,8011] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 27782149 7 (27782149-1) [false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 27782149) ^ ((27782149-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 27782149 7 ((27782149-1)/2) [false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 27782149) ^ ((27782149-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 27782149 7 ((27782149-1)/3) [false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 27782149) ^ ((27782149-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 27782149 7 ((27782149-1)/17) [false,false,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8011 : (7 : ZMod 27782149) ^ ((27782149-1)/8011) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 27782149 7 ((27782149-1)/8011) [false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p17,h17,p17,h17,p8011,h8011,True.intro⟩

theorem p192458969 : Nat.Prime 192458969 := by
  apply A154258.KernelPratt.prime_of_checked 192458969 3 [2,2,2,13,641,2887] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 192458969 3 (192458969-1) [false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 192458969) ^ ((192458969-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192458969 3 ((192458969-1)/2) [false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 192458969) ^ ((192458969-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192458969 3 ((192458969-1)/13) [false,false,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h641 : (3 : ZMod 192458969) ^ ((192458969-1)/641) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192458969 3 ((192458969-1)/641) [false,false,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2887 : (3 : ZMod 192458969) ^ ((192458969-1)/2887) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 192458969 3 ((192458969-1)/2887) [false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p13,h13,p641,h641,p2887,h2887,True.intro⟩

theorem p66121514621 : Nat.Prime 66121514621 := by
  apply A154258.KernelPratt.prime_of_checked 66121514621 2 [2,2,5,7,17,27782149] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 66121514621 2 (66121514621-1) [false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 66121514621) ^ ((66121514621-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66121514621 2 ((66121514621-1)/2) [false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 66121514621) ^ ((66121514621-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66121514621 2 ((66121514621-1)/5) [false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 66121514621) ^ ((66121514621-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66121514621 2 ((66121514621-1)/7) [false,false,true,false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 66121514621) ^ ((66121514621-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66121514621 2 ((66121514621-1)/17) [false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h27782149 : (2 : ZMod 66121514621) ^ ((66121514621-1)/27782149) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 66121514621 2 ((66121514621-1)/27782149) [false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p7,h7,p17,h17,p27782149,h27782149,True.intro⟩

#print axioms p13873
#print axioms p192458969
#print axioms p257141
#print axioms p66121514621
end A154258.OptimalPrimes
